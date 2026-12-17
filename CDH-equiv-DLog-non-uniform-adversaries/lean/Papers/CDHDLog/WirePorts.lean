import WireFrame

/-! A bounded representation of the transition state. Each program
address has a wire, each cell has two and each label has W. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open Machine
open scoped Classical

abbrev Port (P D W : ℕ) :=
  Fin P ⊕ (Tape × Fin D × Bool) ⊕ (Fin D × Fin W) ⊕ (Fin D × Fin W)
def ports (P D W : ℕ) := P + (4*(D*2) + (D*W+D*W))

variable {Ω : Type} {A : Bank Ω} {O : Oracle Ω} {P D W n : ℕ} {S : Ω → Frame}

def sample (s : Frame) : Port P D W → Bool
  | .inl j => decide (s.pc = j.val)
  | .inr (.inl (i,j,b)) => s.bits i j.val b
  | .inr (.inr (.inl (j,k))) => (s.main j.val)[k.val]?.getD false
  | .inr (.inr (.inr (j,k))) => (s.aux j.val)[k.val]?.getD false

def Ready (A : Bank Ω) (P D W : ℕ) (S : Ω → Frame) : Prop :=
  ∀ k : Port P D W, A.has (fun w => sample (S w) k)

def Costed (O : Oracle Ω) (A : Bank Ω) (n P D W : ℕ) (S : Ω → Frame) : Prop :=
  ∀ k : Port P D W, Can O A n (fun w => sample (S w) k)

theorem Ready.pc (h : Ready A P D W S) (i : ℕ) (hi : i < P) :
    A.has (fun w => decide ((S w).pc = i)) := h (.inl ⟨i,hi⟩)

theorem Ready.bits (h : Ready A P D W S) (a : Tape) (j : ℕ) (hj : j < D) (b : Bool) :
    A.has (fun w => (S w).bits a j b) := h (.inr (.inl (a,⟨j,hj⟩,b)))

theorem Ready.main (h : Ready A P D W S) (i : ℕ) (hi : i < D) (j : ℕ) (hj : j < W) :
    A.has (read (fun w => (S w).main i) j) := h (.inr (.inr (.inl (⟨i,hi⟩,⟨j,hj⟩))))

theorem Ready.aux (h : Ready A P D W S) (i : ℕ) (hi : i < D) (j : ℕ) (hj : j < W) :
    A.has (read (fun w => (S w).aux i) j) := h (.inr (.inr (.inr (⟨i,hi⟩,⟨j,hj⟩))))

theorem Ready.peek (h : Ready A P D W S) (i : ℕ) (hi : i < D) :
    Wires A (fun w => take W ((S w).main i)) := by
  refine wires_of_len (k:=W) (fun w => take_length _) ?_
  intro j hj
  have he : read (fun w => take W ((S w).main i)) j = read (fun w => (S w).main i) j := by
    funext w
    simp [read,take,selectBits,List.getElem?_eq_getElem (show j < (List.range W).length by simpa)]
  rw [he]
  exact h.main _ hi _ hj

theorem Costed.layer (h : Costed O A n P D W S) :
    ∃ B, Extend O A B (ports P D W*n) ∧ Ready B P D W S := by
  let l := (Finset.univ : Finset (Port P D W)).toList
  have hl : l.length = ports P D W := by
    simp [l,Port,ports,Tape,Fintype.card_sum,Fintype.card_prod]
  obtain ⟨B,hB,e⟩ := collect l _ (fun k _ => h k) le_rfl
  exact ⟨B,hl ▸ hB,fun k => e k (by simp [l])⟩

theorem Costed.mk
    (hpc : ∀ i, i < P → Can O A n (fun w => decide ((S w).pc = i)))
    (hb : ∀ a i, i < D → ∀ b, Can O A n (fun w => (S w).bits a i b))
    (hm : ∀ i, i < D → ∀ j, j < W → Can O A n (read (fun w => (S w).main i) j))
    (ha : ∀ i, i < D → ∀ j, j < W → Can O A n (read (fun w => (S w).aux i) j)) :
    Costed O A n P D W S := by
  rintro (i|⟨a,i,b⟩|⟨i,j⟩|⟨i,j⟩)
  · exact hpc i i.isLt
  · exact hb a i i.isLt b
  · exact hm i i.isLt j j.isLt
  · exact ha i i.isLt j j.isLt

#print axioms Costed.layer
end CDHDLog.Circuits.Compiler
