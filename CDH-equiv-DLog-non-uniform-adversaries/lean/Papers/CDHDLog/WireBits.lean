import WireBank

/-! Boolean operations, collecting many signals without recomputation,
and representing fixed-length words by available indices. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical
variable {Ω ι : Type} {A B C : Bank Ω} {O : Oracle Ω} {n m k : ℕ}
    {x y z : Signal Ω} {u v : Block Ω}

theorem band (hx : Can O A n x) (hy : Can O A m y) :
    Can O A (n+m+6) (fun w => x w && y w) := by
  simpa only [Bool.not_not] using inv (nand hx hy)

theorem bor (hx : Can O A n x) (hy : Can O A m y) :
    Can O A (n+m+9) (fun w => x w || y w) := by
  have he : (fun w => !(!x w && !y w)) = (fun w => x w || y w) := by
    funext w; cases x w <;> cases y w <;> rfl
  rw [← he]
  exact (nand (inv hx) (inv hy)).mono (by omega)

theorem mux (hx : Can O A n x) (hy : Can O A m y) (hz : Can O A k z) :
    Can O A (2*n+m+k+12) (fun w => if x w then y w else z w) := by
  have he : (fun w => !(!(x w && y w) && !(!x w && z w))) =
      (fun w => if x w then y w else z w) := by
    funext w; cases x w <;> cases y w <;> cases z w <;> rfl
  rw [← he]
  exact (nand (nand hx hy) (nand (inv hx) hz)).mono (by omega)

theorem collect (s : List ι) (f : ι → Signal Ω)
    (h : ∀ i ∈ s, Can O A n (f i)) (hB : A ≤ B) :
    ∃ C : Bank Ω, Extend O B C (s.length*n) ∧ ∀ i ∈ s, C.has (f i) := by
  induction s generalizing B with
  | nil => exact ⟨B,by simpa using (Extend.refl (O:=O) B),by simp⟩
  | cons i s ih =>
    obtain ⟨D,hD,hi⟩ := h i (by simp) B hB
    obtain ⟨E,hE,hs⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) (hB.trans hD.le)
    refine ⟨E,(hD.trans hE).mono (by rw [List.length_cons,add_mul,one_mul]; omega),?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hE.le _ hi
    exact hs j hj

def Wires (A : Bank Ω) (u : Block Ω) : Prop := ∀ i, A.has (read u i)
def BitsCost (O : Oracle Ω) (A : Bank Ω) (n : ℕ) (u : Block Ω) : Prop :=
  ∀ i, Can O A n (read u i)
def Len (u : Block Ω) (k : ℕ) := ∀ w, (u w).length = k
def join (u v : Block Ω) : Block Ω := fun w => u w ++ v w

theorem Len.off (h : Len u k) {i : ℕ} (hi : k ≤ i) :
    read u i = fun _ => false := by
  funext w
  simp [read,List.getElem?_eq_none ((h w).le.trans hi)]

theorem Len.join (h : Len u k) (h' : Len v m) : Len (join u v) (k+m) :=
  fun w => by simp [Compiler.join,h w,h' w]

theorem Wires.weaken (h : Wires A u) (ab : A ≤ B) : Wires B u := fun i => ab _ (h i)
theorem Wires.ready (h : Wires A u) : BitsCost O A n u := fun i => Bank.ready (h i)

theorem Wires.join (h : Wires A u) (h' : Wires A v) (hl : Len u k) :
    Wires A (join u v) := by
  intro i
  by_cases hi : i < k
  · have he : read (Compiler.join u v) i = read u i := by
      funext w
      simp only [read,Compiler.join,List.getElem?_append_left (show i < (u w).length by rw [hl w]; exact hi)]
    rw [he]; exact h i
  · have he : read (Compiler.join u v) i = read v (i-k) := by
      funext w
      simp only [read,Compiler.join,List.getElem?_append_right (show (u w).length ≤ i by
        rw [hl w]; omega),hl w]
    rw [he]; exact h' _

theorem BitsCost.gather (h : BitsCost O A n u) (hl : Len u k) (hB : A ≤ B) :
    ∃ C : Bank Ω, Extend O B C (k*n) ∧ Wires C u := by
  obtain ⟨C,hC,e⟩ := collect (List.range k) (read u) (fun i _ => h i) hB
  refine ⟨C,by simpa using hC,?_⟩
  intro i
  by_cases hi : i < k
  · exact e i (List.mem_range.mpr hi)
  rw [hl.off (not_lt.mp hi)]
  exact C.off

theorem Wires.select (h : Wires A u) (hl : Len u k) :
    ∃ idx : List ℕ, idx.length = k ∧ ∀ w, selectBits (A.data w) idx = u w := by
  choose i hi using h
  refine ⟨(List.range k).map i,by simp,?_⟩
  intro w
  unfold selectBits
  rw [List.map_map]
  have hev (j : ℕ) : (A.data w)[i j]?.getD false = (u w)[j]?.getD false := congrFun (hi j) w
  simp only [Function.comp_def,hev]
  apply List.ext_getElem
  · simp [hl w]
  intro j hj hj'
  simp [List.getElem?_eq_getElem hj']

theorem extract (h : Extend O A B n) (hu : Wires B u) (hl : Len u k) :
    ∃ N : Net, N.cost ≤ n+k ∧ ∀ w, N.eval (O w) (A.data w) = u w := by
  obtain ⟨g,hg,e⟩ := h
  obtain ⟨idx,hi,hu⟩ := hu.select hl
  refine ⟨⟨g,idx⟩,by simp only [Net.cost,hi]; exact Nat.add_le_add_right hg _,?_⟩
  intro w
  simp only [Net.eval,e,hu]

#print axioms extract
end CDHDLog.Circuits.Compiler
