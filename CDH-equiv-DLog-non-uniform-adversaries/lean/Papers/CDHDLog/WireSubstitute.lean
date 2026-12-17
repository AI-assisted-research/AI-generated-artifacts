import PlainNet
import WireCalls

/-! Inline an ordinary oracle circuit at every query. It receives the
same public description on each invocation, including on malformed
queries. No success condition enters the size bound. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
variable {Ω : Type}

def silence : Oracle Ω := fun _ _ => []

def source (u : Block Ω) {k : ℕ} (h : Len u k) : Bank Ω := ⟨u,k,h⟩

theorem source_wires {u : Block Ω} {k : ℕ} (h : Len u k) :
    Wires (source u h) u := fun i => ⟨i,rfl⟩

theorem finish {u v : Block Ω} {k l t : ℕ} (hi : Len u k) (ho : Len v l)
    {B : Bank Ω} (h : Extend silence (source u hi) B t) (hw : Wires B v) :
    ∃ C : Net, C.ordinary ∧ C.cost ≤ 3+3*(t+l) ∧ C.outputs.length = l ∧
      ∀ w, C.run (u w) = v w := by
  obtain ⟨g,hg,e⟩ := h
  obtain ⟨idx,hidx,he⟩ := hw.select ho
  let D : Net := ⟨g,idx⟩
  have hd : D.cost ≤ t+l := by rw [Net.cost,show D.outputs = idx by rfl,hidx]; exact Nat.add_le_add_right hg _
  refine ⟨Erase.net k D,Erase.ordinary _ _,(Erase.bound _ _).trans (by omega),?_,?_⟩
  · exact (List.length_map _).trans hidx
  intro w
  rw [Erase.evaluates _ _ _ (hi w)]
  change selectBits (g.foldl (Gate.step (silence w)) ((source u hi).data w)) idx = _
  rw [e,he]

def plug (z : Block Ω) (D : Net) : Oracle Ω := fun w y => D.run (z w ++ y)

variable {A : Bank Ω} {z u : Block Ω} {l k : ℕ}
theorem plug_gates (D : Net) (hd : D.ordinary) (hz : Len z l)
    (g : List Gate) (hw : Wires A z) (hu : Wires A u) (hl : Len u k) :
    ∃ B, Extend silence A B (gatesCost g*(D.cost+1)) ∧
      Wires B (fun w => g.foldl (Gate.step (plug z D w)) (u w)) := by
  induction g generalizing A u k with
  | nil => exact ⟨A,by simpa [gatesCost] using (Extend.refl (O:=silence) A),hu⟩
  | cons a g ih =>
    cases a with
    | nand i j =>
      have hh := nand (O:=silence) (n:=0) (m:=0) (Bank.ready (hu i)) (Bank.ready (hu j))
      obtain ⟨B,hB,hx⟩ := hh A le_rfl
      have hv := (hu.weaken hB.le).join (single hx) hl
      obtain ⟨C,hC,e⟩ := ih (hw.weaken hB.le) hv (hl.join (m:=1) (fun _ => rfl))
      refine ⟨C,(hB.trans hC).mono ?_,e⟩
      simp only [gatesCost,List.map_cons,List.sum_cons,Gate.cost,add_mul]
      omega
    | ask xs n =>
      have hy : Len (fun w => selectBits (u w) xs) xs.length := fun _ => by simp [selectBits]
      obtain ⟨B,hB,hx⟩ := run_net A silence D hd (hw.join (hu.selected xs) hz) (hz.join hy)
      have hv := (hu.weaken hB.le).join (hx.selected (List.range n)) hl
      obtain ⟨C,hC,e⟩ := ih (hw.weaken hB.le) hv
        (hl.join (m:=n) (fun _ => by simp [selectBits]))
      refine ⟨C,(hB.trans hC).mono ?_,e⟩
      simp only [gatesCost,List.map_cons,List.sum_cons,Gate.cost,add_mul]
      omega

theorem substitute (C D : Net) (hd : D.ordinary) (hz : Len z l) (hu : Len u k) :
    ∃ E : Net, E.ordinary ∧ E.cost ≤ 3+3*(C.cost*(D.cost+1)+C.cost) ∧
    ∀ w, E.run (join z u w) = C.eval (plug z D w) (join z u w) := by
  have hi := hz.join hu
  have hw := source_wires hi
  have h₁ : Wires (source _ hi) z := by
    intro i
    by_cases h : i < l
    · have he : read (join z u) i = read z i := by
        funext w
        simp only [read,join,List.getElem?_append_left (show i < (z w).length by rw [hz w]; exact h)]
      rw [← he]; exact hw _
    · rw [hz.off (not_lt.mp h)]; exact Bank.off _
  obtain ⟨B,hB,he⟩ := plug_gates D hd hz C.gates h₁ hw hi
  obtain ⟨E,hE,hc,_,hh⟩ := finish hi (l:=C.outputs.length)
    (fun _ => by simp [selectBits]) hB (he.selected C.outputs)
  refine ⟨E,hE,hc.trans ?_,hh⟩
  have ht : gatesCost C.gates ≤ C.cost := Nat.le_add_right _ _
  have := Nat.mul_le_mul_right (D.cost+1) ht
  have : C.outputs.length ≤ C.cost := Nat.le_add_left _ _
  omega

#print axioms substitute
end CDHDLog.Circuits.Compiler
