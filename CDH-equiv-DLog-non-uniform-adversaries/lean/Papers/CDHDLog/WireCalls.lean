import WireBits

/-! Composition with an ordinary network, and a call to a variable
oracle on a block of previously available bits. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical
variable {Ω : Type} {A B C : Bank Ω} {O : Oracle Ω} {n m k : ℕ}
    {x : Signal Ω} {u : Block Ω}

theorem wires_of_len (hl : Len u k) (h : ∀ i < k, A.has (read u i)) : Wires A u := by
  intro i
  by_cases hi : i < k
  · exact h i hi
  rw [hl.off (not_lt.mp hi)]
  exact A.off

theorem single (h : A.has x) : Wires A (fun w => [x w]) := by
  apply wires_of_len (k:=1) (fun _ => rfl)
  intro i hi
  obtain rfl : i = 0 := by omega
  exact h

theorem Wires.selected (h : Wires A u) (idx : List ℕ) :
    Wires A (fun w => selectBits (u w) idx) := by
  apply wires_of_len (k:=idx.length) (fun _ => by simp [selectBits])
  intro i hi
  have he : read (fun w => selectBits (u w) idx) i = read u idx[i] := by
    funext w
    simp [read,selectBits,List.getElem?_eq_getElem hi]
  rw [he]
  exact h _

theorem ordinary_gates (A : Bank Ω) (O : Oracle Ω) (g : List Gate)
    (h : ∀ xs n, Gate.ask xs n ∉ g) (hu : Wires A u) (hl : Len u k) :
    ∃ B, Extend O A B (gatesCost g) ∧
      Wires B (fun w => g.foldl (Gate.step (fun _ => [])) (u w)) := by
  induction g generalizing A u k with
  | nil => exact ⟨A,Extend.refl A,hu⟩
  | cons a g ih =>
    cases a with
    | ask xs n => exact (h xs n (by simp)).elim
    | nand i j =>
      have hh := nand (O:=O) (n:=0) (m:=0) (Bank.ready (hu i)) (Bank.ready (hu j))
      obtain ⟨B,hB,hx⟩ := hh A le_rfl
      have hw := (hu.weaken hB.le).join (single hx) hl
      obtain ⟨C,hC,e⟩ := ih B (fun xs n hx => h _ _ (List.mem_cons_of_mem _ hx)) hw
        (hl.join (m:=1) (fun _ => rfl))
      exact ⟨C,(hB.trans hC).mono (by simp [gatesCost,Gate.cost]),e⟩

theorem run_net (A : Bank Ω) (O : Oracle Ω) (N : Net) (h : N.ordinary)
    (hu : Wires A u) (hl : Len u k) :
    ∃ B, Extend O A B N.cost ∧ Wires B (fun w => N.run (u w)) := by
  obtain ⟨B,hB,e⟩ := ordinary_gates A O N.gates h hu hl
  exact ⟨B,hB.mono (Nat.le_add_right _ _),e.selected N.outputs⟩

theorem invoke (N : Net) (h : N.ordinary) (hu : Wires A u) (hl : Len u k) :
    BitsCost O A N.cost (fun w => N.run (u w)) := by
  intro i B hB
  obtain ⟨C,hC,e⟩ := run_net B O N h (hu.weaken hB) hl
  exact ⟨C,hC,e i⟩

def take (n : ℕ) (s : Bits) := selectBits s (List.range n)

@[simp] theorem take_length (s : Bits) : (take n s).length = n := by simp [take,selectBits]

theorem take_exact {s : Bits} (h : s.length = n) : take n s = s := by
  apply List.ext_getElem
  · rw [take_length,h]
  intro i hi hj
  simp [take,selectBits,List.getElem?_eq_getElem hj]

theorem query (n : ℕ) (hu : Wires A u) (hl : Len u k) :
    BitsCost O A (1+k+n) (fun w => take n (O w (u w))) := by
  intro i B hB
  by_cases hi : i < n
  · obtain ⟨idx,he,hx⟩ := (hu.weaken hB).select hl
    let gate := Gate.ask idx n
    let C : Bank Ω := ⟨fun w => Gate.step (O w) (B.data w) gate,B.size+n,
      fun w => by simp [gate,Gate.step,B.length,selectBits]⟩
    have hc : Extend O B C (1+k+n) :=
      ⟨[gate],by simp [gate,gatesCost,Gate.cost,he],fun _ => rfl⟩
    refine ⟨C,hc,B.size+i,?_⟩
    funext w
    simp only [C,gate,read,Gate.step,take,hx,List.getElem?_append_right
      (show (B.data w).length ≤ B.size+i by rw [B.length]; omega),B.length,Nat.add_sub_cancel_left]
  · have hl' : Len (fun w => take n (O w (u w))) n := fun _ => take_length _
    rw [hl'.off (not_lt.mp hi)]
    exact ⟨B,(Extend.refl B).mono (Nat.zero_le _),B.off⟩

#print axioms run_net
#print axioms query
end CDHDLog.Circuits.Compiler
