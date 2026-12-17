import GroupCandidate

/-! Unary thresholds for exact vote counts. Every update appends a row
of bits while retaining all previous signals, so the circuit size is
polynomial in the number of hardwired trials. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler.GroupOps
open scoped Classical
variable {Ω : Type} {p n l m : ℕ} (G : GroupOps Ω p l n)
    {A : Bank Ω} {x y : Ω → ZMod p}

def tally (s : List (Ω → ZMod p)) (x : Ω → ZMod p) (w : Ω) :=
  Nonuniform.votes (x w) (s.map fun y => y w)

def above (s : List (Ω → ZMod p)) (x : Ω → ZMod p) (i : ℕ) : Signal Ω :=
  fun w => decide (i < tally s x w)

theorem tally_cons (s : List (Ω → ZMod p)) (w : Ω) :
    tally (y::s) x w = (if y w = x w then 1 else 0)+tally s x w := by
  simp [tally,Nonuniform.votes]

theorem tally_bound (s : List (Ω → ZMod p)) (x : Ω → ZMod p) (w : Ω) :
    tally s x w ≤ s.length := by
  induction s with
  | nil => exact le_rfl
  | cons y s ih =>
    rw [tally_cons,List.length_cons]
    split <;> omega

theorem row (ha : Wires A G.pub) (hx : Wires A (G.val x)) (hy : Wires A (G.val y))
    {s : List (Ω → ZMod p)} (ht : ∀ i, A.has (above s x i)) (i : ℕ) :
    Can silence A (2*n+15) (above (y::s) x i) := by
  let next := fun w => decide (i < 1+tally s x w)
  have hc : Can silence A 3 next := by
    cases i with
    | zero =>
      have he : next = fun _ => true := by funext w; simp [next]
      rw [he]; exact constant _
    | succ i =>
      have he : next = above s x i := by
        funext w
        apply Bool.eq_iff_iff.mpr
        simp only [next,above,decide_eq_true_eq]
        omega
      rw [he]; exact Bank.ready (ht _)
  have he : above (y::s) x i = fun w =>
      if decide (y w = x w) then next w else above s x i w := by
    funext w
    simp only [above,tally_cons,next,decide_eq_true_eq]
    split <;> simp
  rw [he]
  exact (mux (G.eq A ha y x hy hx) hc (Bank.ready (n:=0) (ht i))).mono (by omega)

def voteCost (m n : ℕ) := m*(2*n+15)

theorem counts (ha : Wires A G.pub) (hx : Wires A (G.val x))
    (s : List (Ω → ZMod p)) (hs : ∀ y ∈ s, Wires A (G.val y)) (hm : s.length ≤ m) :
    ∃ B, Extend silence A B (s.length*voteCost m n) ∧ ∀ i, B.has (above s x i) := by
  induction s with
  | nil =>
    refine ⟨A,by simpa using Extend.refl A,fun i => ?_⟩
    have h : above [] x i = fun _ => false := by funext w; simp [above,tally,Nonuniform.votes]
    rw [h]; exact A.off
  | cons y s ih =>
    obtain ⟨B,hB,hb⟩ := ih (fun z hz => hs _ (List.mem_cons_of_mem _ hz))
      (by rw [List.length_cons] at hm; omega)
    have hh := G.row (ha.weaken hB.le) (hx.weaken hB.le) ((hs y (by simp)).weaken hB.le) hb
    obtain ⟨C,hC,hc⟩ := collect (List.range m) _ (fun i _ => hh i) le_rfl
    refine ⟨C,(hB.trans hC).mono ?_,fun i => ?_⟩
    · rw [List.length_range,List.length_cons,add_mul,one_mul]
      exact le_rfl
    by_cases hi : i < m
    · exact hc _ (List.mem_range.mpr hi)
    have h : above (y::s) x i = fun _ => false := by
      funext w
      exact decide_eq_false (not_lt.mpr ((tally_bound _ _ _).trans (hm.trans (not_lt.mp hi))))
    rw [h]; exact C.off

def compareCost (m n : ℕ) := m*voteCost m n + m*voteCost m n + (m*(3+0+6+9)+3)

theorem more (ha : Wires A G.pub) (hx : Wires A (G.val x)) (hy : Wires A (G.val y))
    (s : List (Ω → ZMod p)) (hs : ∀ z ∈ s, Wires A (G.val z)) (hm : s.length ≤ m) :
    Can silence A (compareCost m n) (fun w => decide (tally s x w < tally s y w)) := by
  intro B hB
  obtain ⟨C,hC,hc⟩ := G.counts (ha.weaken hB) (hx.weaken hB) s
    (fun z hz => (hs _ hz).weaken hB) hm
  have hac := hB.trans hC.le
  obtain ⟨D,hD,hd⟩ := G.counts (ha.weaken hac) (hy.weaken hac) s
    (fun z hz => (hs _ hz).weaken hac) hm
  have hh (i : ℕ) := band (O:=silence) (Compiler.inv (Bank.ready (n:=0) (hD.le _ (hc i))))
    (Bank.ready (n:=0) (hd i))
  have hk := any_bits (List.range m) _ (fun i _ => hh i)
  obtain ⟨E,hE,he⟩ := hk D le_rfl
  refine ⟨E,((hC.trans hD).trans hE).mono ?_,?_⟩
  · rw [List.length_range]
    unfold compareCost
    have := Nat.mul_le_mul_right (voteCost m n) hm
    omega
  convert he using 1
  funext w
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,Bool.not_eq_true',above,
    decide_eq_true_eq,decide_eq_false_iff_not]
  have := (tally_bound s y w).trans hm
  constructor
  · intro h
    exact ⟨tally s x w,by omega,by omega,h⟩
  · rintro ⟨i,hi,hu,hv⟩
    omega

#print axioms more
end CDHDLog.Circuits.Compiler.GroupOps
