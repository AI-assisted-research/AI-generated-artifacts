import Bridge

/-! Composition of circuits with shared wires. A scenario represents a
complete assignment of input and oracle. New gates preserve all existing
signals, so the cost of a sequence of layers is additive. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical
variable {Ω : Type}

abbrev Signal (Ω : Type) := Ω → Bool
abbrev Oracle (Ω : Type) := Ω → Bits → Bits
abbrev Block (Ω : Type) := Ω → Bits
def read (x : Block Ω) (i : ℕ) : Signal Ω := fun w => (x w)[i]?.getD false

structure Bank (Ω : Type) where
  data : Block Ω
  size : ℕ
  length : ∀ w, (data w).length = size

def Bank.has (A : Bank Ω) (x : Signal Ω) : Prop := ∃ i, read A.data i = x
instance : LE (Bank Ω) := ⟨fun A B => ∀ x, A.has x → B.has x⟩
instance : Preorder (Bank Ω) where
  le_refl _ _ := id
  le_trans _ _ _ ab bc x h := bc x (ab x h)

variable {A B C : Bank Ω} {O : Oracle Ω} {n m k : ℕ} {x y : Signal Ω}

theorem Bank.read_false (A : Bank Ω) {i : ℕ} (hi : A.size ≤ i) :
    read A.data i = fun _ => false := by
  funext w
  simp [read,List.getElem?_eq_none (show (A.data w).length ≤ i by rw [A.length]; exact hi)]

theorem Bank.off (A : Bank Ω) : A.has (fun _ => false) := ⟨A.size,A.read_false le_rfl⟩

def gatesCost (g : List Gate) := (g.map Gate.cost).sum

def Extend (O : Oracle Ω) (A B : Bank Ω) (n : ℕ) : Prop :=
  ∃ g : List Gate, gatesCost g ≤ n ∧ ∀ w, g.foldl (Gate.step (O w)) (A.data w) = B.data w

theorem Extend.refl (A : Bank Ω) : Extend O A A 0 := ⟨[],le_rfl,fun _ => rfl⟩

theorem Extend.mono (h : Extend O A B n) (hn : n ≤ m) : Extend O A B m := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g,hg.trans hn,e⟩

theorem Extend.trans (h : Extend O A B n) (h' : Extend O B C m) : Extend O A C (n+m) := by
  obtain ⟨g,hg,e⟩ := h
  obtain ⟨g',hg',e'⟩ := h'
  refine ⟨g++g',by simp only [gatesCost,List.map_append,List.sum_append]; exact Nat.add_le_add hg hg',?_⟩
  intro w
  rw [List.foldl_append,e,e']

theorem appends (O : Bits → Bits) (s : Bits) (g : List Gate) :
    ∃ t, g.foldl (Gate.step O) s = s ++ t := by
  induction g generalizing s with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons a g ih =>
    obtain ⟨t,ht⟩ := ih (Gate.step O s a)
    rw [List.foldl_cons,ht]
    cases a <;> simp only [Gate.step,List.append_assoc] <;> exact ⟨_,rfl⟩

theorem Extend.le (h : Extend O A B n) : A ≤ B := by
  obtain ⟨g,_,hg⟩ := h
  rintro _ ⟨i,rfl⟩
  by_cases hi : i < A.size
  · refine ⟨i,?_⟩
    funext w
    obtain ⟨t,ht⟩ := appends (O w) (A.data w) g
    simp only [read,← hg,ht,List.getElem?_append_left (show i < (A.data w).length by
      rw [A.length]; exact hi)]
  · rw [A.read_false (not_lt.mp hi)]
    exact B.off

/-- A signal can be obtained from the available wires within a budget,
even if the bank has grown since the inputs became available. -/
def Can (O : Oracle Ω) (A : Bank Ω) (n : ℕ) (x : Signal Ω) : Prop :=
  ∀ B : Bank Ω, A ≤ B → ∃ C : Bank Ω, Extend O B C n ∧ C.has x

theorem Can.mono (h : Can O A n x) (hn : n ≤ m) : Can O A m x := by
  intro B hB
  obtain ⟨C,hC,e⟩ := h B hB
  exact ⟨C,hC.mono hn,e⟩

theorem Bank.ready (h : A.has x) : Can O A n x :=
  fun B hB => ⟨B,(Extend.refl B).mono (Nat.zero_le _),hB _ h⟩

theorem free : Can O A n (fun _ => false) := Bank.ready A.off

theorem nand (hx : Can O A n x) (hy : Can O A m y) :
    Can O A (n+m+3) (fun w => !(x w && y w)) := by
  intro B hB
  obtain ⟨C,hC,e⟩ := hx B hB
  obtain ⟨D,hD,⟨j,hj⟩⟩ := hy C (hB.trans hC.le)
  obtain ⟨i,hi⟩ := hD.le _ e
  let gate := Gate.nand i j
  let E : Bank Ω := ⟨fun w => Gate.step (O w) (D.data w) gate,D.size+1,by
    intro w; simp [gate,Gate.step,D.length]⟩
  have he : Extend O D E 3 := ⟨[gate],le_rfl,fun _ => rfl⟩
  refine ⟨E,(hC.trans hD).trans he,D.size,?_⟩
  rw [← hi,← hj]
  funext w
  simp [read,E,gate,Gate.step,D.length]

theorem inv (hx : Can O A n x) : Can O A (n+3) (fun w => !(x w)) := by
  intro B hB
  obtain ⟨C,hC,e⟩ := hx B hB
  have hv : Can O C (0+0+3) (fun w => !(x w && x w)) := nand (n:=0) (m:=0) (Bank.ready e) (Bank.ready e)
  simp only [Bool.and_self] at hv
  obtain ⟨D,hD,hx⟩ := hv C le_rfl
  exact ⟨D,hC.trans hD,hx⟩

theorem constant (b : Bool) : Can O A 3 (fun _ => b) := by
  cases b
  · exact free
  exact inv (n:=0) free

#print axioms nand
end CDHDLog.Circuits.Compiler
