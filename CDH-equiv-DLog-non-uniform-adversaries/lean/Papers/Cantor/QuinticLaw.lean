import IdealComposition

/-! The finite abelian law on reduced representatives of every
squarefree quintic in odd prime characteristic. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

def neutral (f : Pol p) : Reduced f :=
  ⟨1,0,monic_one,by simp,by simp,one_dvd _⟩

def oppositePair (a : Reduced f) : Reduced f :=
  ⟨a.u,-a.v,a.monic,a.small,by simpa using a.lower,by rw [neg_sq]; exact a.divisor⟩

def addPairs (hf : f.natDegree = 5) (a b : Reduced f) : Reduced f :=
  Classical.choose (total hf a b)

theorem rep_neutral (f : Pol p) : rep (neutral f) = 1 := by
  apply le_antisymm
  · rw [Ideal.one_eq_top]; exact le_top
  · rw [← line_one f,Ideal.span_singleton_le_iff_mem]
    have h := first f 1 0
    rw [map_one] at h
    exact h

variable (hp : 2 < p) (hf : f.natDegree = 5) (hs : Squarefree f)
include hp hf hs

theorem addition_rep (a b : Reduced f) :
    Same (rep (addPairs hf a b)) (rep a * rep b) :=
  (cantor_same hp hf hs (Classical.choose_spec (total hf a b))).symm

theorem addition_assoc (a b c : Reduced f) :
    addPairs hf (addPairs hf a b) c = addPairs hf a (addPairs hf b c) := by
  let := domain hf
  have hl := (addition_rep hp hf hs (addPairs hf a b) c).trans ((addition_rep hp hf hs a b).right _)
  have hr := (addition_rep hp hf hs a (addPairs hf b c)).trans ((addition_rep hp hf hs b c).left _)
  rw [mul_assoc] at hl
  exact unique hp hf hs (hl.trans hr.symm)

theorem addition_comm (a b : Reduced f) : addPairs hf a b = addPairs hf b a := by
  let := domain hf
  have h := addition_rep hp hf hs a b
  rw [mul_comm] at h
  exact unique hp hf hs (h.trans (addition_rep hp hf hs b a).symm)

theorem addition_zero (a : Reduced f) : addPairs hf (neutral f) a = a := by
  have h := addition_rep hp hf hs (neutral f) a
  rw [rep_neutral,one_mul] at h
  exact unique hp hf hs h

theorem addition_neg (a : Reduced f) : addPairs hf (oppositePair a) a = neutral f := by
  let := domain hf
  have h := addition_rep hp hf hs (oppositePair a) a
  have he : rep a * rep (oppositePair a) = line (embed f a.u) := norm_id hp hs a.divisor
  rw [mul_comm,he] at h
  apply unique hp hf hs
  rw [rep_neutral]
  exact h.trans (Same.principal (embed_ne a.monic.ne_zero))

def jacobian : Jacobian f := by
  let _ : Finite (Reduced f) := finite_pairs f
  let _ : Add (Reduced f) := ⟨addPairs hf⟩
  let _ : Neg (Reduced f) := ⟨oppositePair⟩
  let _ : Zero (Reduced f) := ⟨neutral f⟩
  let g : AddGroup (Reduced f) := AddGroup.ofLeftAxioms
    (addition_assoc hp hf hs) (addition_zero hp hf hs) (addition_neg hp hf hs)
  let law : AddCommGroup (Reduced f) := { g with add_comm := addition_comm hp hf hs }
  let _ : Fintype (Reduced f) := Fintype.ofFinite _
  refine { law := law, zeroU := rfl, zeroV := rfl, addition := ?_ }
  intro a b c
  change addPairs hf a b = c ↔ Cantor a b c
  have h : Cantor a b (addPairs hf a b) := Classical.choose_spec (total hf a b)
  exact ⟨fun he => he ▸ h,fun hc => (deterministic hp hf hs a b).unique h hc⟩
#check jacobian

#print axioms jacobian
end CDHDLog.Divisor
