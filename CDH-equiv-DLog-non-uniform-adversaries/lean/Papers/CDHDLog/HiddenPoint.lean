import PointFinish

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Construct the hidden point D from the challenge and one accepted
multiplier. The register file containing r and the public parameters
is restored. The only oracle charges are Horner and the root correction.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
open Bits Bits.Regs Explicit Hidden CantorCode

def fetchPowers := (((pick 1).seq exponent).seq under).seq (pick 9)

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (x r : ZMod p)
    (ys : List P.G)

theorem fetchPowers_ok (hp : 2 < p) (u : File) :
    BitEffect fetchPowers (atRest (active a r u))
      (atRest ((RootCode.schedule p).reverse::(p-2).bits::active a r u)) (1000*(ell p+1)^2) := by
  let v := (ell p).bits::(coefficients a++[word (twist a),(RootCode.schedule p).reverse]++u)
  have he := ((pick_ok [word r] p.bits v).seq (exponent_ok p _)).seq
    (under_ok (p-2).bits p.bits _)
  have hh := pick_ok ((p-2).bits::word r::(dataWords a++[word (twist a)]))
    (RootCode.schedule p).reverse u
  simp only [load,load_append,List.length_reverse] at he hh
  apply (he.seq hh).mono
  have := (word_bound r).trans_eq (order_length hp)
  have := (word_bound (twist a)).trans_eq (order_length hp)
  have := (bits_mono (Nat.sub_le p 2)).trans_eq (order_length hp)
  have := data_load hp a
  have := RootCode.schedule_length p
  have := order_length hp
  nlinarith

theorem active_load (hp : 2 < p) (u : File) :
    load (active a r u) ≤ 71*(ell p+1)^2+load u := by
  rw [active,load,load_append]
  nlinarith [params_load hp a,(word_bound r).trans_eq (order_length hp)]

def hiddenPoint :=
  (((setPoint.seq fetchPowers).seq Hidden.prepare).seq (root.seq place)).seq Hidden.finish

def pointTime (p R : ℕ) :=
  2000*(ell p+1)+1000*(ell p+1)^2+
    (5*(ell p ^ 2+2*ell p+1)+5*ell p+2*(71*(ell p+1)^2+R)+9)+
    (RootCode.steps p+122)+(3*ell p+2*(71*(ell p+1)^2+R)+2)

theorem hidden_point (hp : 2 < p) {β : ℝ} (hg : goodCurve β _ J)
    {c : Fin (ell p) → ZMod p} (hc : coordinates J c)
    (hs : IsSquare ((quintic a).eval (r*x))) (u : File) (R : ℕ) (hu : load u ≤ R) :
    let := J.law
    ∃ (y : ZMod p) (hy : y^2 = (quintic a).eval (r*x)),
      Framed P hiddenPoint ⟨atRest (active a r u),[P.g,P.label x],ys⟩
        ⟨atRest (active a r u),handles P (pack a (affine _ (r*x) y hy) 0),ys⟩
        (pointTime p R) (5+RootCode.calls p) := by
  let := J.law
  let v := active a r u
  let y := ordinate P a (r*x)
  have hm : (quintic a).eval 0 = a 0 := by simp [quintic]
  have hns := hc.2.2.2.2.1
  rw [hm] at hns
  have hn := Implicit.nonsquare_correct _ hns
  have hy : y^2 = (quintic a).eval (r*x) := Implicit.root_correct P _ hns _ hs
  refine ⟨y,hy,?_⟩
  rw [point_bank P a J _ _ hy]
  have h₁ := setPoint_ok P a x r ys hp u
  have h₂ := fetchPowers_ok a r hp u
  have h₃ := Hidden.prepare_ok (RootCode.schedule p) p v
  have h₄ := root_place P a (r*x) ys hp hn (hg.2.1 _) hs v
  have h₅ := Hidden.finish_ok p v
  have he := (((h₁.seq (Framed.bit h₂ _ _)).seq (Framed.bit h₃ _ _)).seq h₄).seq
    (Framed.bit h₅ _ _)
  apply he.mono
  · have := RootCode.schedule_length p
    have := (bits_mono (Nat.sub_le p 2)).trans_eq (order_length hp)
    have ht := (length_encode v).trans ((active_load a r hp u).trans (Nat.add_le_add_left hu _))
    unfold pointTime
    omega
  · omega

#print axioms hidden_point
end CDHDLog.Machine.Public.Labels
