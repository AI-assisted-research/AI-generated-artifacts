import ThetaLevel

/-! A local obstruction to a strictly positive minimum of the squared norm
of a pair of positive-level sections in dimension two. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Filter Topology

theorem no_min_line {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hn : F 0 ≠ 0)
    (hG : G 0 = 0) (hd : HasDerivAt G 0 0) {B : ℝ} (hB : 0 < B)
    (h : ∀ t, ‖F 0‖^2 + B*‖t‖^2 ≤ ‖F t‖^2 + ‖G t‖^2) : False := by
  have he := hd.isLittleO.def (Real.sqrt_pos.mpr (half_pos hB))
  simp only [hG,smul_zero,sub_zero] at he
  have hm : ∀ᶠ t : ℂ in 𝓝 0, ‖F 0‖^2 + B/2*‖t‖^2 ≤ ‖F t‖^2 := by
    filter_upwards [he] with t ht
    have hh := pow_le_pow_left₀ (norm_nonneg _) ht 2
    rw [mul_pow,Real.sq_sqrt (half_pos hB).le] at hh
    linarith [h t]
  have hl : IsLocalMin (norm ∘ F) 0 := by
    filter_upwards [hm] with t ht
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (by positivity)).trans ht)
  have hc := (Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm
    (Eventually.of_forall hF) hl).resolve_right hn
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℂ), F t = F 0 ∧ ‖F 0‖^2 + B/2*‖t‖^2 ≤ ‖F t‖^2 ∧ t ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds hc).and
      ((eventually_nhdsWithin_of_eventually_nhds hm).and (eventually_mem_set.mpr self_mem_nhdsWithin))
  obtain ⟨t,ht,ht',ht0⟩ := hh.exists
  rw [ht] at ht'
  exact (not_lt.mpr ht') (lt_add_of_pos_right _ (by positivity))

theorem cancel_sq (a b x y : ℂ) :
    ‖conj a*x + conj b*y‖^2 + ‖a*y-b*x‖^2 = (‖a‖^2 + ‖b‖^2) * (‖x‖^2 + ‖y‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.sq_norm,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self,map_mul,map_add,map_sub,starRingEnd_self_apply]
  ring

theorem direction (L : Plane →L[ℂ] ℂ) : ∃ v, v ≠ 0 ∧ L v = 0 := by
  by_contra! h
  have hi : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun x hx => by_contra fun hn => h x hn hx
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  simp [Plane,Module.finrank_prod] at hl

theorem no_min_pair {F G : Plane → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (hn : 0 < ‖F 0‖^2 + ‖G 0‖^2)
    (h : ∀ v : Plane, v ≠ 0 → ∃ B : ℝ, 0 < B ∧ ∀ t : ℂ,
      ‖F 0‖^2 + ‖G 0‖^2 + B*‖t‖^2 ≤ ‖F (t • v)‖^2 + ‖G (t • v)‖^2) : False := by
  let f (z : Plane) := conj (F 0)*F z + conj (G 0)*G z
  let g (z : Plane) := F 0*G z - G 0*F z
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hg0 : g 0 = 0 := sub_eq_zero.mpr (mul_comm _ _)
  have he (z : Plane) : ‖f z‖^2 + ‖g z‖^2 =
      (‖F 0‖^2 + ‖G 0‖^2) * (‖F z‖^2 + ‖G z‖^2) := cancel_sq _ _ _ _
  have he₀ := he 0
  rw [hg0,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at he₀
  have hf₀ : f 0 ≠ 0 := fun h' => by
    rw [h',norm_zero,zero_pow (by decide : 2 ≠ 0)] at he₀
    exact (mul_pos hn hn).ne he₀
  obtain ⟨v,hv,hd⟩ := direction (fderiv ℂ g 0)
  obtain ⟨B,hB,h⟩ := h v hv
  have ht : HasDerivAt (fun t : ℂ => g (t • v)) 0 0 := by
    have hd' := ((hg ((0:ℂ) • v)).hasFDerivAt).comp_hasDerivAt 0
      ((hasDerivAt_id (0:ℂ)).smul_const v)
    simpa [Function.comp_def,hd] using hd'
  apply no_min_line (F := fun t : ℂ => f (t • v)) (by fun_prop)
    (by simpa using hf₀) (by simpa using hg0) ht (mul_pos hn hB)
  intro t
  rw [zero_smul,he,he₀,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (h t) hn.le

#print axioms no_min_pair
end CDHDLog.HyperII.Series
