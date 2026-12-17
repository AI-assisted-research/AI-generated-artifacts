import Curves

/-! Corollary 4 on p. 5. Separate the genus-two realization input and
the change of polynomial coordinates from the remaining proof. -/
noncomputable section
namespace CDHDLog
open Filter Polynomial

/-- The order-realization input from [6, Theorem 1.1] in the manuscript's
interval, expressed using our reduced-coordinate law. Its translation from
geometric Jacobians still needs justification. -/
def LPP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 8100 < p →
    ∃ excluded : Finset ℕ, excluded.card ≤ p ∧
      ∀ m : ℕ, (m : ℝ) ∈ interval ((p : ℝ)^2) → m ∉ excluded →
        ∃ (f : Pol p) (J : Jacobian f), f.natDegree = 5 ∧ Squarefree f ∧ cardJ J = m

/-- The required consequence of making a quintic monic and translating
away its quartic coefficient. -/
def NormalizeQuintic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 < p →
    ∀ (f : Pol p) (J : Jacobian f), f.natDegree = 5 → Squarefree f →
      ∃ (a : Fin 4 → ZMod p) (J' : Jacobian (quintic a)),
        Squarefree (quintic a) ∧ cardJ J' = cardJ J

variable {p : ℕ} [Fact p.Prime] {f : Pol p}

theorem cyclic_of_squarefree (J : Jacobian f) (hs : Squarefree (cardJ J)) :
    ∃ a, generates J a := by
  let := J.law
  let := J.finite
  have : IsZGroup (Multiplicative (Reduced f)) := IsZGroup.of_squarefree (by
    rw [Nat.card_congr (Multiplicative.ofAdd (α := Reduced f)).symm,
      Nat.card_eq_fintype_card]
    exact hs)
  obtain ⟨a, ha⟩ := IsCyclic.exists_monoid_generator (α := Multiplicative (Reduced f))
  refine ⟨a.toAdd, fun c => ?_⟩
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp (ha (Multiplicative.ofAdd c))
  exact ⟨n, congrArg Multiplicative.toAdd hn⟩

/-- A root gives a reduced pair (X−x,0). Its Cantor double is the identity,
so it is incompatible with an odd number of reduced classes. -/
theorem rootless (J : Jacobian f) (ho : Odd (cardJ J)) (x : ZMod p) :
    f.eval x ≠ 0 := by
  intro hx
  let := J.law
  let := J.finite
  let a : Reduced f := {
    u := X - C x
    v := 0
    monic := monic_X_sub_C x
    small := by simp
    lower := by simp
    divisor := by simp [dvd_iff_isRoot, IsRoot, hx] }
  have hd : a + a = 0 := by
    apply (J.addition a a 0).mpr
    refine ⟨a.u, 1, 0, 0, a.monic, dvd_refl _, dvd_refl _, ?_, ?_, ?_⟩
    · simp [a]
    · simp [a]
    · have hself : a.u * a.u / a.u^2 = 1 := by
        rw [← sq, EuclideanDomain.div_self (pow_ne_zero _ a.monic.ne_zero)]
      have hz : a.v = 0 := rfl
      have hdone := Reduce.done (0 : Reduced f)
      rw [J.zeroU, J.zeroV] at hdone
      simpa [hz, hself] using hdone
  have ha : a = 0 := by
    have hc : cardJ J • a = 0 := card_nsmul_eq_zero
    obtain ⟨n,hn⟩ := ho
    rw [hn, add_smul, one_smul, mul_comm, mul_smul, two_smul, hd, smul_zero, zero_add] at hc
    exact hc
  have he : X - C x = (1 : Pol p) := (congrArg Reduced.u ha).trans J.zeroU
  have := congrArg natDegree he
  simp at this

/-- For X=p² the count from Proposition 2 exceeds the exceptional
set of size p in the realization theorem. -/
theorem corollary4_of_realization (realize : LPP) (normal : NormalizeQuintic) :
    Corollary4 := by
  intro b hb h
  obtain ⟨c,hc,he⟩ := h
  have grow : Tendsto (fun p : ℕ => (p : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 8100, grow.eventually he,
    (Real.tendsto_log_atTop.comp grow).eventually (eventually_gt_atTop 1)]
    with p hp hcount hlog
  intro inst
  change 1 < Real.log ((p : ℝ)^2) at hlog
  obtain ⟨ms,hm,hsize⟩ := hcount
  obtain ⟨bad,hbad,hw⟩ := realize p hp
  have hcard : bad.card < ms.card := by
    refine lt_of_le_of_lt hbad ?_
    have hl := Real.log_pos hlog
    have hu : 0 < Real.log ((p : ℝ)^2) := by linarith
    have hs := Real.one_lt_exp_iff.mpr (show
      0 < c * Real.log ((p : ℝ)^2) / Real.log (Real.log ((p : ℝ)^2)) by positivity)
    rw [Real.sqrt_sq (by positivity : 0 ≤ (p : ℝ))] at hsize
    have ht : (p : ℝ) < ms.card := (lt_mul_of_one_lt_right (by positivity) hs).trans_le hsize
    exact_mod_cast ht
  obtain ⟨m,hm₁,hm₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hI,hodd,hsq,hpr⟩ := hm m hm₁
  obtain ⟨F,J,hdeg,hfree,horder⟩ := hw m hI hm₂
  obtain ⟨a,J',hs,hj⟩ := normal p (by omega) F J hdeg hfree
  have heq := hj.trans horder
  rw [← heq] at hI hodd hsq hpr
  refine ⟨a, J', hs, rootless J' hodd, cyclic_of_squarefree J' hsq, hodd, hsq, hI, ?_⟩
  intro q hq hd
  have hx := hpr q hq hd
  rw [Real.log_pow] at hx
  norm_num at hx
  constructor <;> linarith

#print axioms corollary4_of_realization
end CDHDLog
