import Curves

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
p. 5. Draft counting proofs for Lemma 5. The geometric uniqueness hypothesis
below is separate from the combinatorial and asymptotic arguments.
-/
noncomputable section
namespace CDHDLog
open Finset Filter
open scoped Classical

/-- Count a finite source by bounding every fiber over the target. -/
private theorem count_fibers {A B : Type} (S : Finset A) (T : Finset B)
    (F : A → B) (k : ℕ) (maps : ∀ a ∈ S, F a ∈ T)
    (hf : ∀ b ∈ T, (S.filter fun a => F a = b).card ≤ k) :
    S.card ≤ T.card * k := by
  have covers : S ⊆ T.biUnion (fun b => S.filter fun a => F a = b) := by
    intro a ha
    exact mem_biUnion.mpr ⟨F a, maps a ha, mem_filter.mpr ⟨ha, rfl⟩⟩
  calc
    _ ≤ _ := card_le_card covers
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _b ∈ T, k := sum_le_sum hf
    _ = _ := by simp

/-- Affine point classes are distinct. Two nonconjugate points determine
their reduced degree-two class up to swapping the ordered pair. -/
def pairUnique {A G : Type} [AddCommGroup G] (S : Finset A) (D : A → G) : Prop :=
  Set.InjOn D (S : Set A) ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S, ∀ y' ∈ S,
    D x + D y ≠ 0 → D x + D y = D x' + D y' →
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x')

/-- Bound m² by counting pairs of points mapping into a subgroup H.
The conjugate pairs contribute at most m. All remaining fibers have size ≤ 2. -/
theorem point_pair_bound {A G : Type} [AddCommGroup G] [Fintype G]
    (S : Finset A) (D : A → G) (H : AddSubgroup G)
    (hD : pairUnique S D) (hm : ∀ x ∈ S, D x ∈ H) :
    S.card ^ 2 ≤ S.card + 2 * Nat.card H := by
  let F : A × A → G := fun t => D t.1 + D t.2
  let P := S ×ˢ S
  let Z := P.filter (fun t => F t = 0)
  let N := P.filter (fun t => ¬ F t = 0)
  have hz : Z.card ≤ S.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ ht => (mem_product.mp (mem_filter.mp ht).1).1
    · rintro ⟨x,y⟩ hx ⟨x',y'⟩ hy e
      change x = x' at e
      subst x'
      obtain ⟨hm₁, h₁⟩ := mem_filter.mp hx
      obtain ⟨hm₂, h₂⟩ := mem_filter.mp hy
      have hy' : y = y' := hD.1 (mem_product.mp hm₁).2 (mem_product.mp hm₂).2
        (add_left_cancel (show D x + D y = D x + D y' from h₁.trans h₂.symm))
      rw [hy']
  let T := (H : Set G).toFinset
  have hn : N.card ≤ T.card * 2 := by
    apply count_fibers N T F 2
    · intro t ht
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp ht).1
      exact Set.mem_toFinset.mpr (H.add_mem (hm _ h₁) (hm _ h₂))
    intro g _
    let B := N.filter fun a => F a = g
    by_cases h : B.Nonempty
    · obtain ⟨⟨x,y⟩, h⟩ := h
      obtain ⟨hn₁, he₁⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hn₁).1
      have sub : B ⊆ {(x,y), (y,x)} := by
        rintro ⟨x',y'⟩ ht
        obtain ⟨hn₂, he₂⟩ := mem_filter.mp ht
        obtain ⟨hx',hy'⟩ := mem_product.mp (mem_filter.mp hn₂).1
        rcases hD.2 x hx y hy x' hx' y' hy' (mem_filter.mp hn₁).2
          (he₁.trans he₂.symm) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
      exact (card_le_card sub).trans (card_insert_le _ _ |>.trans (by simp))
    · change B.card ≤ _
      simp [not_nonempty_iff_eq_empty.mp h]
  have hc : T.card = Nat.card H := by simp [T, Nat.card_eq_fintype_card]
  have hzn : Z.card + N.card = S.card ^ 2 := by
    unfold Z N
    rw [card_filter_add_card_filter_not]
    simp [P, sq]
  omega

/-- Remaining geometric and group-theoretic inputs to Lemma 5. Q indexes
the subgroups of prime index and S the affine points mapping into each.
The expected subgroup size is N/q. The upper bound here uses N ≤ 2p²
and q ≥ 16 b (log p)⁴. -/
def subgroupCover {p : ℕ} [Fact p.Prime] {f : Pol p} (J : Jacobian f) (b : ℝ) : Prop :=
  let := J.law
  ∃ (Q : Finset ℕ) (H : ℕ → AddSubgroup (Reduced f))
    (S : ℕ → Finset (ZMod p × ZMod p)) (D : ZMod p × ZMod p → Reduced f),
    (Q.card : ℝ) ≤ 4 * Real.log p ∧
    (exceptions J).toFinset ⊆ Q.biUnion S ∧
    ∀ q ∈ Q, pairUnique (S q) D ∧ (∀ x ∈ S q, D x ∈ H q) ∧
      16 * b * Real.log p ^ 4 * Nat.card (H q) ≤ 2 * (p : ℝ)^2

private theorem point_real_bound {m h b L x : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hx : 0 ≤ x) (hm : m^2 ≤ m + 2*h) (hh : 16*b*L^4*h ≤ 2*x^2) :
    m ≤ 1 + x / (2 * Real.sqrt b * L^2) := by
  by_cases hsmall : m ≤ 1
  · exact hsmall.trans (le_add_of_nonneg_right (by positivity))
  have hm' : (m-1)^2 ≤ 2*h := by nlinarith
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  have hs : ((m-1) * (2 * Real.sqrt b * L^2))^2 ≤ x^2 := by
    calc
      _ = (m-1)^2 * (4*b*L^4) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hb.le]
        ring
      _ ≤ 2*h * (4*b*L^4) := mul_le_mul_of_nonneg_right hm' (by positivity)
      _ ≤ _ := by linarith
  exact le_of_sq_le_sq hs hx

/-- Uniform finite bound on exceptional points from the subgroup cover. -/
theorem exception_bound {p : ℕ} [Fact p.Prime] {f : Pol p} (J : Jacobian f)
    {b : ℝ} (hb : 0 < b) (hc : subgroupCover J b) :
    ((exceptions J).ncard : ℝ) ≤ 4 * Real.log p +
      2 * p / (Real.sqrt b * Real.log p) := by
  let := J.law
  let := J.finite
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hL := Real.log_pos hp
  obtain ⟨Q,H,S,D,hQ,hsub,hdata⟩ := hc
  let B : ℝ := 1 + p / (2 * Real.sqrt b * Real.log p^2)
  have he : (exceptions J).ncard ≤ ∑ q ∈ Q, (S q).card := by
    rw [Set.ncard_eq_toFinset_card']
    exact (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ ∑ q ∈ Q, ((S q).card : ℝ) := by exact_mod_cast he
    _ ≤ ∑ _q ∈ Q, B := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hu,hm,hh⟩ := hdata q hq
      apply point_real_bound hb hL (Nat.cast_nonneg p) _ hh
      exact_mod_cast point_pair_bound (S q) D (H q) hu hm
    _ = Q.card * B := by simp
    _ ≤ 4 * Real.log p * B := mul_le_mul_of_nonneg_right hQ (by unfold B; positivity)
    _ = _ := by
      unfold B
      have hs := Real.sqrt_pos.mpr hb
      field_simp
      ring

/-- Lemma 5 follows from the indicated geometric and subgroup inputs,
without an additional asymptotic estimate. -/
theorem lemma5_of_cover
    (cover : ∀ b : ℝ, 0 < b → ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∀ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)), goodCurve b _ J →
        subgroupCover J b) : Lemma5 := by
  intro b hb ε hε
  have hs := Real.sqrt_pos.mpr hb
  have large := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have small := (Real.isLittleO_log_id_atTop.bound (show 0 < ε/8 by positivity))
  filter_upwards [cover b hb, large.eventually (eventually_ge_atTop (4/(ε * Real.sqrt b))),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually small] with p hc hL hlog
  intro inst a J hg
  have hp : (1:ℝ) < p := by exact_mod_cast inst.out.one_lt
  have hpos := Real.log_pos hp
  change 4/(ε * Real.sqrt b) ≤ Real.log p at hL
  rw [div_le_iff₀ (by positivity)] at hL
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hpos, abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p)] at hlog
  apply (exception_bound J hb (hc a J hg)).trans
  have hsmall : 2 * p / (Real.sqrt b * Real.log p) ≤ ε * p / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  linarith

#print axioms point_pair_bound
#print axioms exception_bound
#print axioms lemma5_of_cover
end CDHDLog
