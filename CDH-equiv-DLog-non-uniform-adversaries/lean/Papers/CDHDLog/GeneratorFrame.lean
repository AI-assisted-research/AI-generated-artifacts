import RootPoint
import OrderInputs
import OrderTail

/-! Fill the generator and zero accumulator bank from the six parsed
registers. Retain the root parameters for the later hidden square root. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs RootCode Implicit CantorCode

variable {p : ℕ} [Fact p.Prime] (P : Presentation p) (hp : 2 < p)
    (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) {c : Fin (ell p) → ZMod p}

def fillFrame := (prepareParams.seq evaluateRoot).seq makePoint

def fillTime (l : ℕ) :=
  526000*(l+1)^4+ordinateTime l+(600*(l+1)+transferCost pointMap*(l+1)^3)

include hp P in
theorem fillFrame_ok (hc : coordinates J c) (u : File) :
    let := J.law
    ∃ B, generates J B ∧ BitEffect fillFrame (atRest (dataWords a ++ u))
      (atRest (frame (pack a B 0) ++ (params a ++ u))) (fillTime (ell p)) := by
  let := J.law
  have hs : ∃ j : Fin (ell p), ¬IsSquare (a 0 + (j.val : ZMod p)) := by
    simpa [quintic] using hc.2.2.2.2.1
  have hy : (ordinate P a)^2 = (quintic a).eval 1 :=
    root_correct P _ hs _ hc.2.2.1
  refine ⟨affine _ _ _ hy,affine_generates J hy (hc.2.2.2.1 _ hy),?_⟩
  exact ((prepareParams_ok hp a u).seq (evaluateRoot_ok P hp a hc.2.1 u)).seq
    (makePoint_ok hp a J _ hy u)

def stageFrame := ((bury 6).seq fillFrame).seq (expose 23)

def stageTime (l : ℕ) :=
  200*(l+1)+6*(l^4+1)^2+9+fillTime l+(500*(l+1)^3+6*(l^4+1)^2+9)

include hp P in
theorem stageFrame_ok (hc : coordinates J c) :
    let := J.law
    ∃ B, generates J B ∧ BitEffect stageFrame (atRest ((productAll p).bits::dataWords a))
      (atRest ((productAll p).bits::(frame (pack a B 0) ++ params a))) (stageTime (ell p)) := by
  let := J.law
  obtain ⟨B,hB,hf⟩ := fillFrame_ok P hp a J hc [(productAll p).bits]
  rw [← List.append_assoc] at hf
  have h₁ := bury_ok (dataWords a) (productAll p).bits []
  have h₂ := expose_ok (frame (pack a B 0) ++ params a) (productAll p).bits []
  rw [data_length,List.append_nil] at h₁
  rw [List.length_append,frame_size,params_length,List.append_nil] at h₂
  refine ⟨B,hB,?_⟩
  apply ((h₁.seq hf).seq h₂).mono
  have hm := primeTail_length (ell p ^ 4) 0
  rw [primeTail_end] at hm
  change (productAll p).bits.length ≤ _ at hm
  have hl := frame_load (pack a B 0)
  unfold weight at hl
  rw [order_length hp] at hl
  rw [load_append]
  unfold stageTime
  have := params_load hp a
  have := data_load hp a
  have := Nat.pow_le_pow_right (show 0<ell p+1 by omega) (show 2≤3 by decide)
  nlinarith

def addCutoff := ((pick 17).seq squareTop).seq squareTop

include hp in
theorem addCutoff_ok (x y : Reduced (quintic a)) :
    let v := (productAll p).bits::(frame (pack a x y) ++ params a)
    BitEffect addCutoff (atRest v) (atRest ((ell p ^ 4).bits::v))
      (31000*(ell p+1)^3+12*(ell p^4+1)^2) := by
  let v := (productAll p).bits::(frame (pack a x y) ++ params a)
  have h₁ := pick_ok ((productAll p).bits::(frame (pack a x y) ++ [p.bits])) (ell p).bits
    (coefficients a ++ [word (twist a),(schedule p).reverse])
  rw [List.length_cons,List.length_append,frame_size,List.length_singleton,
    List.cons_append,List.append_assoc,List.singleton_append] at h₁
  have h₂ := squareTop_ok (ell p) v
  have h₃ := squareTop_ok (ell p ^ 2) v
  rw [← pow_mul,show 2*2=4 by decide] at h₃
  apply ((h₁.seq h₂).seq h₃).mono
  rw [load,load_append,load,load,order_length hp]
  have hm := primeTail_length (ell p ^ 4) 0
  rw [primeTail_end] at hm
  change (productAll p).bits.length ≤ _ at hm
  have hl := frame_load (pack a x y)
  unfold weight at hl
  rw [order_length hp] at hl
  have := length_bits (ell p)
  have hs := mul_length (ell p) (ell p)
  rw [← pow_two] at hs
  have := Nat.pow_le_pow_right (show 0<ell p+1 by omega) (show 2≤3 by decide)
  nlinarith

#print axioms stageFrame_ok
#print axioms addCutoff_ok
end CDHDLog.Machine.Public.Explicit
