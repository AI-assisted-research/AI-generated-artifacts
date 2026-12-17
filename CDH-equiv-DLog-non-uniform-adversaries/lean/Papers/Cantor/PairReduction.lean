import IdealBar

/-! A Cantor degree reduction preserves the ideal class. The proof
works in arbitrary input degree, with a squarefree quintic model. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f u v w : Pol p}

theorem reduction_product (hp : 2 < p) (hf : f.natDegree = 5) (hs : Squarefree f)
    (hu : u.Monic) (hd : u ∣ f-v^2) (hw : Associated w ((f-v^2)/u)) (hm : w.Monic) :
    pairId f u v * pairId f w v = line (Yminus f v) := by
  let := domain hf
  have ha := Associated.mul_left u hw
  rw [EuclideanDomain.mul_div_cancel' hu.ne_zero hd] at ha
  have hw' : w ∣ f-v^2 := (dvd_mul_left _ _).trans ha.dvd
  apply eq_of_size (x:=embed f (u*w)) (embed_ne (mul_ne_zero hu.ne_zero hm.ne_zero))
  · apply prod_le
    · rw [Ideal.mem_span_singleton,← map_mul]
      apply dvd_trans _ (map_dvd (embed f) ha.symm.dvd)
      rw [← opposite]
      exact dvd_mul_right _ _
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · rw [size_mul,size_pair hp hs hd,size_pair hp hs hw',map_mul,line_mul]
  · have hn : QuadraticAlgebra.norm (Yminus f v) = -(f-v^2) := by
      simp [QuadraticAlgebra.norm_def,Yminus]; ring
    rw [size_line,hn]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      (Associated.map (embed f) ha.symm.neg_left)

theorem reduction_step (hp : 2 < p) (hf : f.natDegree = 5) (hs : Squarefree f)
    (hu : u.Monic) (hd : u ∣ f-v^2) (hw : Associated w ((f-v^2)/u)) (hm : w.Monic) :
    Same (pairId f u v) (pairId f w ((-v)%w)) := by
  have ha := Associated.mul_left u hw
  rw [EuclideanDomain.mul_div_cancel' hu.ne_zero hd] at ha
  have hw' : w ∣ f-v^2 := (dvd_mul_left _ _).trans ha.dvd
  have hy : Yminus f v ≠ 0 := by
    intro h
    exact one_ne_zero (show (1 : Pol p) = 0 from congrArg QuadraticAlgebra.im h)
  rw [mod_id (show w ∣ f-(-v)^2 by rwa [neg_sq])]
  refine ⟨embed f w,Yminus f v,embed_ne hm.ne_zero,hy,?_⟩
  rw [← reduction_product hp hf hs hu hd hw hm,← norm_id hp hs hw']
  ac_rfl

theorem reduction_same (hp : 2 < p) (hf : f.natDegree = 5) (hs : Squarefree f)
    {a : Reduced f} (hr : Reduce f u v a) (hu : u.Monic) :
    Same (pairId f u v) (rep a) := by
  let := domain hf
  induction hr with
  | done a => exact Same.refl _
  | step _ hd hw hm _ ih =>
    exact (reduction_step hp hf hs hu hd hw hm).trans (ih hm)

#print axioms reduction_same
end CDHDLog.Divisor
