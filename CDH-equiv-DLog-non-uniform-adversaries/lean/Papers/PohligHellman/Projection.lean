import Curves

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Algebraic correctness of the squarefree Pohlig–Hellman algorithm.
The equations use abstract group operations and equality. Compiling these
operations on implicit reduced pairs into the oracle machine remains open.
-/
noncomputable section
namespace CDHDLog
open Finset
open scoped Classical
section
variable {G : Type} [AddCommGroup G]

/-- Test the primes in a public finite list using the generator alone. -/
def discover (B : G) (Q : Finset ℕ) :=
  Q.filter fun q => ((∏ x ∈ Q, x) / q) • B ≠ 0

/-- Recover exactly the prime factors, including when the order is one. -/
theorem discover_correct (B : G) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hs : Squarefree (addOrderOf B)) (hsub : (addOrderOf B).primeFactors ⊆ Q) :
    discover B Q = (addOrderOf B).primeFactors := by
  ext q
  rw [discover, mem_filter]
  by_cases hq : q ∈ Q
  · have hrepl : (∏ x ∈ Q, x) / q = ∏ x ∈ Q.erase q, x := by
      rw [← prod_erase_mul Q (fun x => x) hq, Nat.mul_div_cancel _ (hQ q hq).pos]
    rw [hrepl, ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, and_iff_right hq]
    have hprime : ∀ x ∈ Q.erase q, Nat.Prime x :=
      fun x hx => hQ x (mem_erase.mp hx).2
    have hn : (∏ x ∈ Q.erase q, x) ≠ 0 := prod_ne_zero_iff.mpr fun x hx => (hprime x hx).ne_zero
    constructor
    · intro h
      by_contra hq'
      apply h
      have ht : (addOrderOf B).primeFactors ⊆ Q.erase q :=
        fun x hx => mem_erase.mpr ⟨by rintro rfl; contradiction, hsub hx⟩
      have hdiv := prod_dvd_prod_of_subset _ _ (fun x => x) ht
      rwa [Nat.prod_primeFactors_of_squarefree hs] at hdiv
    · intro hq' hd
      have h := Nat.primeFactors_mono hd hn hq'
      rw [Nat.primeFactors_prod hprime] at h
      exact (mem_erase.mp h).1 rfl
  · exact iff_of_false (fun h => hq h.1) (fun h => hq (hsub h))

/-- The scan uses the public base B and the implicit class D. Summing the
matching indices is a total convention, since a valid projection has one match. -/
def scan (B D : G) (N q : ℕ) :=
  ∑ j ∈ (range q).filter (fun j => j • ((N/q) • B) = (N/q) • D), j

theorem projection_order (B : G) (hB : addOrderOf B ≠ 0) {q : ℕ}
    (hq : q ∣ addOrderOf B) : addOrderOf ((addOrderOf B / q) • B) = q := by
  rw [addOrderOf_nsmul_of_dvd _ (Nat.div_dvd_of_dvd hq), Nat.div_div_self hq hB]
  exact Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_dvd_of_pos hq (Nat.pos_of_ne_zero hB)).ne',
    Nat.le_of_dvd (Nat.pos_of_ne_zero hB) hq⟩

theorem scan_correct (B : G) (d : ℕ) (hB : addOrderOf B ≠ 0)
    {q : ℕ} (hq : q ∣ addOrderOf B) :
    scan B (d • B) (addOrderOf B) q = d % q := by
  have hp := Nat.pos_of_dvd_of_pos hq (Nat.pos_of_ne_zero hB)
  have he : (range q).filter (fun j => j • ((addOrderOf B / q) • B) =
      (addOrderOf B / q) • (d • B)) = {d % q} := by
    ext j
    rw [mem_filter, mem_range, mem_singleton, smul_comm (addOrderOf B / q) d,
      nsmul_inj_mod, projection_order B hB hq]
    constructor
    · rintro ⟨hj,he⟩
      rwa [Nat.mod_eq_of_lt hj] at he
    · rintro rfl
      exact ⟨Nat.mod_lt d hp, Nat.mod_mod _ _⟩
  rw [scan, he, sum_singleton]

private theorem disjointPrimes (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) :
    Q.toList.Pairwise (Function.onFun Nat.Coprime (fun q => q)) :=
  Q.nodup_toList.pairwise_of_forall_ne fun a ha b hb hne =>
    (Nat.coprime_primes (hQ a (mem_toList.mp ha)) (hQ b (mem_toList.mp hb))).mpr hne

/-- Reconstruct the explicit class using CRT on the already discovered
factors. This does not factor a large integer or enumerate the whole group. -/
def reconstruct (B D : G) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) : G :=
  let T := discover B Q
  let N := ∏ q ∈ T, q
  let hd := disjointPrimes T (fun q hq => hQ q (mem_filter.mp hq).1)
  (Nat.chineseRemainderOfList (scan B D N) (fun q => q) T.toList hd).val • B

theorem reconstruct_correct (B D : G) (hd : ∃ d : ℕ, d • B = D)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hs : Squarefree (addOrderOf B)) (hsub : (addOrderOf B).primeFactors ⊆ Q) :
    reconstruct B D Q hQ = D := by
  obtain ⟨d,rfl⟩ := hd
  let T := discover B Q
  have ht : T = (addOrderOf B).primeFactors := discover_correct B Q hQ hs hsub
  have hn : (∏ q ∈ T, q) = addOrderOf B := by rw [ht, Nat.prod_primeFactors_of_squarefree hs]
  have hres : ∀ q ∈ T.toList, d ≡ scan B (d • B) (∏ q ∈ T, q) q [MOD q] := by
    intro q hq
    have hq' := mem_toList.mp hq
    rw [ht] at hq'
    rw [hn, scan_correct B d hs.ne_zero (Nat.mem_primeFactors.mp hq').2.1]
    exact (Nat.mod_modEq d q).symm
  have he := Nat.chineseRemainderOfList_modEq_unique (scan B (d • B) (∏ q ∈ T, q))
    (fun q => q) T.toList (disjointPrimes T (fun q hq => hQ q (mem_filter.mp hq).1)) hres
  have hmod : (T.toList.map (fun q => q)).prod = addOrderOf B := by simp [hn]
  rw [hmod] at he
  apply nsmul_eq_nsmul_iff_modEq.mpr
  exact he.symm

end
section Curve
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

/-- Reduced pair for a rational affine point. -/
def affine (f : Pol p) (x y : ZMod p) (h : y^2 = f.eval x) : Reduced f where
  u := X - C x
  v := C y
  monic := monic_X_sub_C x
  small := by simp
  lower := by rw [degree_X_sub_C]; exact lt_of_le_of_lt degree_C_le (by decide)
  divisor := dvd_iff_isRoot.mpr (by simp [IsRoot,h])

theorem affine_generates (J : Jacobian f) {x y : ZMod p} (h : y^2 = f.eval x)
    (hg : pointGenerates J x y) : generates J (affine f x y h) := by
  obtain ⟨⟨u,v,_,_,_,_⟩,hu,hv,he⟩ := hg
  change u = _ at hu
  change v = _ at hv
  subst u v
  exact he

def smallPrimes (p : ℕ) := (range (ell p ^ 4 + 1)).filter Nat.Prime

omit [Fact p.Prime] in
theorem smallPrimes_prime (q : ℕ) (hq : q ∈ smallPrimes p) : q.Prime :=
  (mem_filter.mp hq).2

theorem prime_cover {b : ℝ} (J : Jacobian f) (hg : goodCurve b f J) :
    (cardJ J).primeFactors ⊆ smallPrimes p := by
  intro q hq
  obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hp := (Fact.out : p.Prime).pos
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hpow : (p : ℝ) ≤ 2 ^ ell p := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) p
  have hlog : Real.log p ≤ ell p := by
    apply (Real.log_le_log hp' hpow).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) h2
  have hq' := (hg.2.2.2.2.2.2 q hprime hd).2
  have hlog' := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp)
  have he := hq'.trans (pow_le_pow_left₀ hlog' hlog 4)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast he)), hprime⟩

/-- Order tests and CRT use only the public prime cutoff, not the group order. -/
def restoreClass (J : Jacobian f) (B D : Reduced f) : Reduced f :=
  let := J.law
  reconstruct B D (smallPrimes p) smallPrimes_prime

theorem restore_correct {b : ℝ} (J : Jacobian f) (hg : goodCurve b f J)
    (B D : Reduced f) (hB : generates J B) : restoreClass J B D = D := by
  let := J.law
  let := J.finite
  have ho : addOrderOf B = cardJ J := by
    have hz : ∀ a, a ∈ AddSubgroup.zmultiples B := by
      intro a
      obtain ⟨d,rfl⟩ := hB a
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples B) d
    rw [addOrderOf_eq_card_of_forall_mem_zmultiples hz, Nat.card_eq_fintype_card]
    rfl
  apply reconstruct_correct B D (hB D) (smallPrimes p) smallPrimes_prime
  · rw [ho]; exact hg.2.2.2.2.1
  · rw [ho]; exact prime_cover J hg

/-- Public multiplier order. The outer loop runs over the greedy list. -/
def multipliers (f : Pol p) (c : Fin (ell p) → ZMod p) :=
  (List.finRange (ell p)).flatMap fun j =>
    (List.finRange (1000 * ell p^2)).map fun i => c j * (f.eval 0)^i.val

theorem multiplier_count (c : Fin (ell p) → ZMod p) :
    (multipliers f c).length = 1000 * ell p^3 := by
  unfold multipliers
  simp [List.length_flatMap]
  ring

def findMultiplier (f : Pol p) (c : Fin (ell p) → ZMod p) (a : ZMod p) :=
  (multipliers f c).find? fun r => decide (IsSquare (f.eval (r*a)))

theorem find_success {b : ℝ} (J : Jacobian f) (hg : goodCurve b f J)
    (c : Fin (ell p) → ZMod p) (hc : coordinates J c) (a : ZMod p) (ha : a ≠ 0) :
    ∃ r, findMultiplier f c a = some r ∧ r ≠ 0 ∧ IsSquare (f.eval (r*a)) := by
  unfold findMultiplier
  cases h : List.find? _ _ with
  | none =>
    obtain ⟨j,i,hs⟩ := hc.2.2.2.2.2 a ha
    have hm : c j * (f.eval 0)^i.val ∈ multipliers f c :=
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
    exact False.elim (List.find?_eq_none.mp h _ hm (decide_eq_true hs))
  | some r =>
    refine ⟨r,rfl,?_,by simpa using List.find?_some h⟩
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact mul_ne_zero (hc.1 j).1.1 (pow_ne_zero _ (hg.2.1 0))

/-- Semantic algorithm. The root routine is a parameter. Calling it once
on the selected hidden input is sufficient. B is explicit and public. -/
def recover (J : Jacobian f) (B : Reduced f) (c : Fin (ell p) → ZMod p)
    (root : ZMod p → ZMod p) (a : ZMod p) : ZMod p :=
  if a = 0 then 0 else
    match findMultiplier f c a with
    | none => 0
    | some r =>
      let y := root (f.eval (r*a))
      if h : y^2 = f.eval (r*a) then
        let D := affine f (r*a) y h
        Neg.neg ((restoreClass J B D).u.eval 0) / r
      else 0

/-- Algebraic correctness for every hidden field input, including zero.
The choice of sign of either square root is immaterial. -/
theorem recover_correct {b : ℝ} (J : Jacobian f) (hg : goodCurve b f J)
    (c : Fin (ell p) → ZMod p) (hc : coordinates J c)
    (root : ZMod p → ZMod p) (hr : ∀ z, IsSquare z → (root z)^2 = z)
    (a : ZMod p) :
    recover J (affine f 1 (root (f.eval 1)) (hr _ hc.2.2.1)) c root a = a := by
  let B := affine f 1 (root (f.eval 1)) (hr _ hc.2.2.1)
  have hB : generates J B := affine_generates J _ (hc.2.2.2.1 _ (hr _ hc.2.2.1))
  by_cases ha : a = 0
  · simp [recover,ha]
  obtain ⟨r,he,hn,hs⟩ := find_success J hg c hc a ha
  have hy := hr _ hs
  change recover J B c root a = a
  simp only [recover, ha, ↓reduceIte, he, hy, ↓reduceDIte, restore_correct J hg B _ hB]
  simp [affine, hn]

end Curve
#print axioms discover_correct
#print axioms reconstruct_correct
#print axioms recover_correct
end CDHDLog
