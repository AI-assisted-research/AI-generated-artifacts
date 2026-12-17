import Mathlib

/-!
# Non-uniform CDH and discrete logarithms

Section 6 of "Discrete logarithms from Diffie--Hellman with four field
elements of advice". The earlier exact reduction is an explicit input.

We work in exponent coordinates. A value of type K on a group wire means
[g^x] with exponent x. This is denotational semantics: no decoding operation
is provided to the CDH solver. Equality of group wires is equality of their
exponents. An invalid solver output is normalized to the identity upstream.

For each order we fix a tape simultaneously for all good descriptions, all
queries and all rivals. A finite averaging argument constructs the tape
one entry at a time. This bypasses both rejection sampling and a union
bound over adaptive transcripts. No effective search for the tape is needed.
-/

noncomputable section
open scoped BigOperators Classical
namespace Nonuniform

section Averages

variable {X Y : Type} [Fintype X] [Fintype Y]

def mean (f : X → ℝ) : ℝ := (∑ x, f x) / (Fintype.card X : ℝ)

theorem mean_const [Nonempty X] (a : ℝ) : mean (fun _ : X => a) = a := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem mean_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem mean_mul (a : ℝ) (f : X → ℝ) :
    mean (fun x => a * f x) = a * mean f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem mean_sub (f g : X → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  unfold mean
  rw [Finset.sum_sub_distrib, sub_div]

theorem mean_add (f g : X → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

theorem mean_sum (f : X → Y → ℝ) :
    mean (fun x => ∑ y, f x y) = ∑ y, mean (fun x => f x y) := by
  unfold mean
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem mean_prod (f : X × Y → ℝ) :
    mean f = mean (fun x => mean (fun y => f (x,y))) := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, ← Finset.sum_mul] <;> ring

theorem mean_swap (f : X → Y → ℝ) :
    mean (fun x => mean (fun y => f x y)) =
    mean (fun y => mean (fun x => f x y)) := by
  unfold mean
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

theorem mean_equiv (e : X ≃ X) (f : X → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  unfold mean
  exact congrArg (fun a : ℝ => a / (Fintype.card X : ℝ)) (e.sum_comp f)

theorem some_le_mean [Nonempty X] (f : X → ℝ) : ∃ x, f x ≤ mean f := by
  by_contra! h
  have hsum : (∑ _x : X, mean f) < ∑ x, f x :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => h x)
  have hlt : mean (fun _ : X => mean f) < mean f :=
    div_lt_div_of_pos_right hsum (by positivity : 0 < (Fintype.card X : ℝ))
  rw [mean_const] at hlt
  exact (lt_irrefl _ hlt)

def hit (P : Prop) : ℝ := if P then 1 else 0

theorem hit_bounds (P : Prop) : 0 ≤ hit P ∧ hit P ≤ 1 := by
  unfold hit
  split <;> norm_num

theorem hit_mono {P Q : Prop} (h : P → Q) : hit P ≤ hit Q := by
  by_cases hp : P
  · simp [hit, hp, h hp]
  · simpa [hit, hp] using (hit_bounds Q).1

end Averages

/-! ## Deterministic simultaneous amplification by finite averaging -/

section Potential

variable {I S : Type} [Fintype I] [Fintype S] [Nonempty S]

def potential (w : I → S → ℝ) (l : List S) (i : I) : ℝ :=
  (l.map (w i)).prod

theorem potential_nn (w : I → S → ℝ) (hw : ∀ i s, 0 ≤ w i s)
    (l : List S) (i : I) : 0 ≤ potential w l i := by
  induction l with
  | nil => simp [potential]
  | cons s l ih =>
    simp only [potential, List.map_cons, List.prod_cons]
    exact mul_nonneg (hw i s) ih

theorem choose_steps (w : I → S → ℝ) (hw : ∀ i s, 0 ≤ w i s)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hs : ∀ i, mean (w i) ≤ ρ) (t : ℕ) :
    ∃ l : List S, l.length = t ∧
      (∑ i, potential w l i) ≤ (Fintype.card I : ℝ) * ρ ^ t := by
  induction t with
  | zero => exact ⟨[], rfl, by simp [potential]⟩
  | succ t ih =>
    obtain ⟨l, hl, htotal⟩ := ih
    obtain ⟨s, h⟩ := some_le_mean (fun s => ∑ i, potential w l i * w i s)
    refine ⟨s :: l, by simp [hl], ?_⟩
    calc
      (∑ i, potential w (s :: l) i) = ∑ i, potential w l i * w i s := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [potential, List.map_cons, List.prod_cons]
        exact mul_comm _ _
      _ ≤ mean (fun r => ∑ i, potential w l i * w i r) := h
      _ = ∑ i, potential w l i * mean (w i) := by
        rw [mean_sum (fun r i => potential w l i * w i r)]
        simp only [mean_mul]
      _ ≤ ∑ i, potential w l i * ρ := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hs i) (potential_nn w hw l i)
      _ ≤ (Fintype.card I : ℝ) * ρ ^ (t+1) := by
        rw [← Finset.sum_mul, pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right htotal hρ

def rounds (k b : ℕ) := (12 * k) * (b + 1)

def rate (k : ℕ) : ℝ := 1 - 1 / (12 * (k : ℝ))

theorem rate_nn {k : ℕ} (hk : 0 < k) : 0 ≤ rate k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  unfold rate
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 12 * (k : ℝ))).mpr
    (by linarith))

theorem decay {k b n : ℕ} (hk : 0 < k) (hn : n ≤ 2 ^ b) :
    (n : ℝ) * rate k ^ rounds k b < 1 := by
  let a : ℝ := 1 / (12 * (k : ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  have hp := one_add_mul_le_pow (show (-2 : ℝ) ≤ a by linarith) (12*k)
  have he : (((12*k : ℕ) : ℝ) * a) = 1 := by
    unfold a
    push_cast
    field_simp
  rw [he] at hp
  have hmul : rate k * (1+a) ≤ 1 := by
    change (1-a)*(1+a) ≤ 1
    nlinarith [sq_nonneg a]
  have hr := rate_nn hk
  have hblock : rate k ^ (12*k) ≤ (1/2 : ℝ) := by
    have hu : (rate k * (1+a)) ^ (12*k) ≤ 1 :=
      pow_le_one₀ (mul_nonneg hr (by linarith)) hmul
    rw [mul_pow] at hu
    have hh := mul_le_mul_of_nonneg_left hp (pow_nonneg hr (12*k))
    linarith
  have hn' : (n : ℝ) ≤ (2 : ℝ)^b := by exact_mod_cast hn
  unfold rounds
  rw [pow_mul]
  calc
    _ ≤ (2 : ℝ)^b * (1/2 : ℝ)^(b+1) :=
      mul_le_mul hn' (pow_le_pow_left₀ (pow_nonneg hr _) hblock _)
        (pow_nonneg (pow_nonneg hr _) _) (by positivity)
    _ = 1/2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    _ < 1 := by norm_num

theorem simultaneous (w : I → S → ℝ) (hw : ∀ i s, 0 ≤ w i s)
    (k b : ℕ) (hk : 0 < k) (hb : Fintype.card I ≤ 2^b)
    (hs : ∀ i, mean (w i) ≤ rate k) :
    ∃ l : List S, l.length = rounds k b ∧ ∀ i, potential w l i < 1 := by
  obtain ⟨l, hl, h⟩ := choose_steps w hw _ (rate_nn hk) hs (rounds k b)
  refine ⟨l, hl, fun i => ?_⟩
  have hle : potential w l i ≤ ∑ j, potential w l j :=
    Finset.single_le_sum (f := potential w l) (fun j _ => potential_nn w hw l j)
      (Finset.mem_univ i)
  exact lt_of_le_of_lt (hle.trans h) (decay hk hb)

end Potential

/-! ## Random self-reduction, in exponent coordinates -/

section Randomize
variable {K : Type} [Field K] [Fintype K]

abbrev Pair (K : Type) := K × K
abbrev Seed (K : Type) [Field K] := Kˣ × Pair K
abbrev Solver (K : Type) := Pair K → K

def target (x : Pair K) : K := x.1 * x.2

def success (A : Solver K) : ℝ := mean (fun x => hit (A x = target x))

/-- The arithmetic here uses only group operations, public scalars and A. -/
def candidate (A : Solver K) (x : Pair K) (s : Seed K) : K :=
  let r := (s.1 : K)
  let c := s.2.1
  let d := s.2.2
  (A (r*x.1+c, x.2+d) - r*d*x.1 - c*x.2 - c*d) / r

def shift (x : Pair K) (r : Kˣ) : Pair K ≃ Pair K where
  toFun z := ((r : K)*x.1 + z.1, x.2 + z.2)
  invFun y := (y.1 - (r : K)*x.1, y.2 - x.2)
  left_inv z := by apply Prod.ext <;> (try dsimp only) <;> ring
  right_inv y := by apply Prod.ext <;> (try dsimp only) <;> ring

def residual (A : Solver K) (x y : Pair K) (r : Kˣ) : K :=
  target x + (A y - target y) / (r : K)

theorem candidate_eq (A : Solver K) (x z : Pair K) (r : Kˣ) :
    candidate A x (r,z) = residual A x (shift x r z) r := by
  have hr : (r : K) ≠ 0 := r.ne_zero
  change (A ((r : K)*x.1+z.1, x.2+z.2) - (r : K)*z.2*x.1 - z.1*x.2 - z.1*z.2) /
    (r : K) = x.1*x.2 + (A ((r : K)*x.1+z.1, x.2+z.2) -
      ((r : K)*x.1+z.1)*(x.2+z.2)) / (r : K)
  field_simp
  <;> ring

theorem distribution (A : Solver K) (x : Pair K) (f : K → ℝ) :
    mean (fun s => f (candidate A x s)) =
      mean (fun y => mean (fun r => f (residual A x y r))) := by
  rw [mean_prod (X := Kˣ) (Y := Pair K)]
  calc
    _ = mean (fun r => mean (fun y => f (residual A x y r))) := by
      apply congrArg mean
      funext r
      simp only [candidate_eq]
      exact mean_equiv (shift x r) (fun y => f (residual A x y r))
    _ = _ := mean_swap (fun r y => f (residual A x y r))

theorem correct_probability (A : Solver K) (x : Pair K) :
    mean (fun s => hit (candidate A x s = target x)) = success A := by
  rw [distribution A x (fun y => hit (y = target x))]
  unfold success
  apply congrArg mean
  funext y
  have he (r : Kˣ) : residual A x y r = target x ↔ A y = target y := by
    rw [residual, add_eq_left, div_eq_iff r.ne_zero, zero_mul, sub_eq_zero]
  simp only [he, mean_const]

theorem unique_ratio (A : Solver K) (x y : Pair K) (z : K) (hz : z ≠ target x)
    {r t : Kˣ} (hr : residual A x y r = z) (ht : residual A x y t = z) :
    r = t := by
  have step (s : Kˣ) (h : residual A x y s = z) :
      A y - target y = (z - target x) * (s : K) := by
    apply (div_eq_iff s.ne_zero).mp
    unfold residual at h
    rw [← h]
    ring
  apply Units.ext
  exact mul_left_cancel₀ (sub_ne_zero.mpr hz) ((step r hr).symm.trans (step t ht))

theorem wrong_probability (A : Solver K) (x : Pair K) (z : K) (hz : z ≠ target x) :
    mean (fun s => hit (candidate A x s = z)) ≤ 1 / (Fintype.card Kˣ : ℝ) := by
  rw [distribution A x (fun y => hit (y = z))]
  rw [← mean_const (X := Pair K) (1 / (Fintype.card Kˣ : ℝ))]
  apply mean_mono
  intro y
  unfold mean
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : ∃ t, residual A x y t = z
  · obtain ⟨t, ht⟩ := h
    calc
      _ ≤ ∑ r : Kˣ, hit (r = t) :=
        Finset.sum_le_sum fun r _ => hit_mono fun hr => unique_ratio A x y z hz hr ht
      _ = 1 := by
        rw [Finset.sum_eq_single t]
        · simp [hit]
        · intro r _ hne
          simp [hit, hne]
        · simp
  · have hn : ∀ t, residual A x y t ≠ z := fun t ht => h ⟨t, ht⟩
    simp [hit, hn]

/-- A correct vote multiplies the potential by 3/4. A rival vote costs 4/3. -/
def weight (A : Solver K) (x : Pair K) (z : K) (s : Seed K) : ℝ :=
  1 - (1/4) * hit (candidate A x s = target x) +
    (1/3) * hit (candidate A x s = z)

theorem weight_nn (A : Solver K) (x : Pair K) (z : K) (s : Seed K) :
    0 ≤ weight A x z s := by
  unfold weight
  linarith [(hit_bounds (candidate A x s = target x)).2,
    (hit_bounds (candidate A x s = z)).1]

theorem drift (A : Solver K) (x : Pair K) (z : K) (hz : z ≠ target x)
    (k : ℕ) (hk : 0 < k) (hsize : 2*k ≤ Fintype.card Kˣ)
    (hgood : 1 / (k : ℝ) ≤ success A) :
    mean (weight A x z) ≤ rate k := by
  have hsize' : 2 * (k : ℝ) ≤ (Fintype.card Kˣ : ℝ) := by exact_mod_cast hsize
  have hbad := (wrong_probability A x z hz).trans
    (one_div_le_one_div_of_le (by positivity : 0 < 2 * (k : ℝ)) hsize')
  change mean (fun s => 1 - (1/4) * hit (candidate A x s = target x) +
    (1/3) * hit (candidate A x s = z)) ≤ 1 - 1 / (12 * (k : ℝ))
  rw [mean_add, mean_sub, mean_const, mean_mul, mean_mul, correct_probability]
  have hscale : 1 / (12 * (k : ℝ)) = 1 / 12 * (1 / (k : ℝ)) := by
    rw [div_mul_div_comm, one_mul]
  have hscale' : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / (k : ℝ)) := by
    rw [div_mul_div_comm, one_mul]
  rw [hscale]
  rw [hscale'] at hbad
  linarith

end Randomize

/-! ## Plurality using equality tests on the candidate list -/

section Plurality
variable {K : Type}

def votes (z : K) : List K → ℕ
  | [] => 0
  | y :: ys => (if y = z then 1 else 0) + votes z ys

/-- Scan the candidates. The initial default is the identity. -/
def best (score : K → ℕ) (d : K) : List K → K
  | [] => d
  | y :: ys =>
    let z := best score d ys
    if score z < score y then y else z

theorem best_ge (score : K → ℕ) (d : K) (l : List K) (x : K) (hx : x ∈ l) :
    score x ≤ score (best score d l) := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    simp only [best]
    split
    · rcases hx with rfl | h
      · exact le_rfl
      · exact (ih h).trans (le_of_lt (by assumption))
    · rcases hx with rfl | h
      · exact le_of_not_gt (by assumption)
      · exact ih h

theorem absent (x : K) (l : List K) (h : x ∉ l) : votes x l = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have hne : y ≠ x := fun e => h (by simp [e])
    have hn : x ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    simp [votes, hne, ih hn]

def plurality [Zero K] (l : List K) : K := best (fun z => votes z l) 0 l

theorem wins [Zero K] [Nontrivial K] (l : List K) (x : K)
    (h : ∀ z, z ≠ x → votes z l < votes x l) : plurality l = x := by
  have hx : x ∈ l := by
    by_contra hn
    obtain ⟨y, hy⟩ := exists_ne x
    have hu := h y hy
    rw [absent x l hn] at hu
    exact Nat.not_lt_zero _ hu
  by_contra ne
  exact (not_lt_of_ge (best_ge (fun z => votes z l) 0 l x hx)) (h _ ne)

variable [Field K]

theorem potential_votes (A : Solver K) (x : Pair K) (z : K) (hz : z ≠ target x)
    (l : List (Seed K)) :
    potential (fun _ : Unit => weight A x z) l () *
      (4/3 : ℝ) ^ votes (target x) (l.map (candidate A x)) =
      (4/3 : ℝ) ^ votes z (l.map (candidate A x)) := by
  induction l with
  | nil => simp [potential, votes]
  | cons s l ih =>
    simp only [potential, List.map_cons, List.prod_cons, votes, pow_add] at ih ⊢
    rw [← ih]
    by_cases hc : candidate A x s = target x
    · have hw : candidate A x s ≠ z := fun e => hz (e.symm.trans hc)
      simp only [weight, hit, if_pos hc, if_neg hw, pow_zero, pow_one]
      <;> ring
    · by_cases hw : candidate A x s = z
      · simp only [weight, hit, if_neg hc, if_pos hw, pow_zero, pow_one]
        <;> ring
      · simp only [weight, hit, if_neg hc, if_neg hw, pow_zero]
        <;> ring

theorem votes_lt (A : Solver K) (x : Pair K) (z : K) (hz : z ≠ target x)
    (l : List (Seed K)) (h : (l.map (weight A x z)).prod < 1) :
    votes z (l.map (candidate A x)) < votes (target x) (l.map (candidate A x)) := by
  have he := potential_votes A x z hz l
  unfold potential at he
  by_contra! hle
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4/3) hle
  have hlt := mul_lt_mul_of_pos_right h
    (by positivity : 0 < (4/3 : ℝ) ^ votes (target x) (l.map (candidate A x)))
  rw [one_mul, he] at hlt
  exact (not_lt_of_ge hpow) hlt

end Plurality

/-! ## One tape for all descriptions sharing an order -/

section Tape
variable {K D : Type} [Field K] [Fintype K] [Fintype D]

/-- Brute force on a small order. Compare the first input with each
public constant, then multiply the second input by that public scalar. -/
def enumeratePair (x : Pair K) : K :=
  ∑ c : K, if c = x.1 then c * x.2 else 0

theorem enumerate_eq (x : Pair K) : enumeratePair x = target x := by
  unfold enumeratePair
  rw [Finset.sum_eq_single x.1]
  · simp [target]
  · intro y _ hne
    simp [hne]
  · simp

def amplify (k : ℕ) (l : List (Seed K)) (A : Solver K) (x : Pair K) : K :=
  if Fintype.card K ≤ 2*k then enumeratePair x
  else plurality (l.map (candidate A x))

abbrev Test (D K : Type) := D × Pair K × K

theorem common_tape (A : D → Solver K) (k b : ℕ) (hk : 0 < k)
    (hb : Fintype.card (Test D K) ≤ 2 ^ b) :
    ∃ l : List (Seed K), l.length ≤ rounds k b ∧
      ∀ d, 1 / (k : ℝ) ≤ success (A d) → amplify k l (A d) = target := by
  by_cases hs : Fintype.card K ≤ 2*k
  · refine ⟨[], Nat.zero_le _, fun d _ => ?_⟩
    funext x
    simp [amplify, hs, enumerate_eq]
  have hsize : 2*k ≤ Fintype.card Kˣ := by
    rw [Fintype.card_units]
    omega
  let eligible : Test D K → Prop := fun i =>
    1 / (k : ℝ) ≤ success (A i.1) ∧ i.2.2 ≠ target i.2.1
  let w : Subtype eligible → Seed K → ℝ := fun i =>
    weight (A i.val.1) i.val.2.1 i.val.2.2
  have hw : ∀ i s, 0 ≤ w i s := fun i s => weight_nn _ _ _ _
  have hcard := (Fintype.card_subtype_le eligible).trans hb
  have hd : ∀ i, mean (w i) ≤ rate k := fun i =>
    drift _ _ _ i.property.2 k hk hsize i.property.1
  obtain ⟨l, hl, h⟩ := simultaneous w hw k b hk hcard hd
  refine ⟨l, le_of_eq hl, fun d good => ?_⟩
  funext x
  rw [amplify, if_neg hs]
  apply wins
  intro z hz
  exact votes_lt (A d) x z hz l (h ⟨(d,x,z), good, hz⟩)

def logSuccess (B : K → K) : ℝ := mean (fun x => hit (B x = x))

def reverseSolver (B : K → K) (x : Pair K) : K := B x.1 * x.2

theorem reverse_bound (B : K → K) : logSuccess B ≤ success (reverseSolver B) := by
  unfold success logSuccess
  rw [mean_prod (X := K) (Y := K)]
  apply mean_mono
  intro x
  rw [← mean_const (X := K) (hit (B x = x))]
  apply mean_mono
  intro y
  exact hit_mono fun h => congrArg (fun u => u*y) h

theorem reverse_exact (B : K → K) (h : ∀ x, B x = x) :
    reverseSolver B = target := by
  funext x
  simp [reverseSolver, target, h]

theorem success_le (A : Solver K) : success A ≤ 1 := by
  unfold success
  rw [← mean_const (X := Pair K) 1]
  exact mean_mono fun x => (hit_bounds _).2

theorem logSuccess_nn (B : K → K) : 0 ≤ logSuccess B := by
  unfold logSuccess
  rw [← mean_const (X := K) 0]
  exact mean_mono fun x => (hit_bounds _).1

theorem logSuccess_exact (B : K → K) (h : ∀ x, B x = x) : logSuccess B = 1 := by
  simp [logSuccess, h, hit, mean_const]

end Tape

/-! ## Description distributions, order tables and the exact reduction

The order index identifies a numerical order. All descriptions for that
order use the same exponent field. For the manuscript take K = ZMod p.
The parameter b bounds the bits needed to index (d, query, rival) within
one order. There is no polynomial bound on the number of descriptions.
-/

structure OrderData where
  K : Type
  [fieldK : Field K]
  [finiteK : Fintype K]
  D : Type
  [finiteD : Fintype D]

attribute [instance] OrderData.fieldK OrderData.finiteK OrderData.finiteD

structure Level where
  O : Type
  [finiteO : Fintype O]
  data : O → OrderData
  b : ℕ
  tests : ∀ o, Fintype.card (Test (data o).D (data o).K) ≤ 2 ^ b

attribute [instance] Level.finiteO

namespace Level
variable (L : Level)

abbrev Public := (o : L.O) × (L.data o).D
abbrev CDH := (o : L.O) → (L.data o).D → Solver (L.data o).K
abbrev DL := (o : L.O) → (L.data o).D → (L.data o).K → (L.data o).K
abbrev Tapes := (o : L.O) → List (Seed (L.data o).K)
abbrev Advice := L.O → List Bool

structure Law where
  mass : L.Public → ℝ
  nn : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

/-- Only per-order advice existence is assumed. The simulation may query
the supplied function adaptively. It is total even on inconsistent answers. -/
structure Reduction where
  bits : ℕ
  run : (o : L.O) → List Bool → (L.data o).D → Solver (L.data o).K →
    (L.data o).K → (L.data o).K
  exactAt : ∀ o, ∃ a : List Bool, a.length ≤ 4 * bits ∧
    ∀ d x, run o a d target x = x

variable {L}

def Valid (R : L.Reduction) (a : L.Advice) : Prop :=
  ∀ o, (a o).length ≤ 4 * R.bits ∧ ∀ d x, R.run o (a o) d target x = x

theorem advice_table (R : L.Reduction) :
    ∃ a : L.Advice, Valid R a ∧
      (∑ o, (a o).length) ≤ Fintype.card L.O * (4 * R.bits) := by
  choose a ha using R.exactAt
  refine ⟨a, ha, ?_⟩
  calc
    _ ≤ ∑ _o : L.O, 4 * R.bits := Finset.sum_le_sum fun o _ => (ha o).1
    _ = _ := by simp

def compose (R : L.Reduction) (a : L.Advice) (A : L.CDH) : L.DL :=
  fun o d => R.run o (a o) d (A o d)

theorem exact_table (R : L.Reduction) :
    ∃ a : L.Advice, Valid R a ∧ ∀ A : L.CDH,
      (∀ o d, A o d = target) → ∀ o d x, compose R a A o d x = x := by
  obtain ⟨a, ha, _⟩ := advice_table R
  refine ⟨a, ha, fun A h o d x => ?_⟩
  unfold compose
  rw [h o d]
  exact (ha o).2 d x

def boost (k : ℕ) (t : L.Tapes) (A : L.CDH) : L.CDH :=
  fun o d => amplify k (t o) (A o d)

def backwards (B : L.DL) : L.CDH := fun o d => reverseSolver (B o d)

def cdhAvg (μ : L.Law) (A : L.CDH) : ℝ :=
  ∑ i : L.Public, μ.mass i * success (A i.1 i.2)

def dlAvg (μ : L.Law) (B : L.DL) : ℝ :=
  ∑ i : L.Public, μ.mass i * logSuccess (B i.1 i.2)

theorem converse (μ : L.Law) (B : L.DL) : dlAvg μ B ≤ cdhAvg μ (backwards B) :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (reverse_bound _) (μ.nn i)

def SolvesGood (k : ℕ) (A : L.CDH) (B : L.DL) : Prop :=
  ∀ o d, 1 / (k : ℝ) ≤ success (A o d) → ∀ x, B o d x = x

/-- Correctness holds simultaneously on all good descriptions. -/
theorem fix_tapes (R : L.Reduction) (A : L.CDH) (k : ℕ) (hk : 0 < k) :
    ∃ (a : L.Advice) (t : L.Tapes), Valid R a ∧
      (∀ o, (t o).length ≤ rounds k L.b) ∧
      SolvesGood k A (compose R a (boost k t A)) := by
  obtain ⟨a, ha, _⟩ := advice_table R
  choose t ht using fun o : L.O => common_tape (A o) k L.b hk (L.tests o)
  refine ⟨a, t, ha, fun o => (ht o).1, fun o d h x => ?_⟩
  unfold compose boost
  rw [(ht o).2 d h]
  exact (ha o).2 d x

theorem average_gap (μ : L.Law) (k : ℕ) (A : L.CDH) (B : L.DL)
    (h : SolvesGood k A B) : cdhAvg μ A ≤ dlAvg μ B + 1 / (k : ℝ) := by
  have hp (i : L.Public) :
      success (A i.1 i.2) ≤ logSuccess (B i.1 i.2) + 1 / (k : ℝ) := by
    by_cases g : 1 / (k : ℝ) ≤ success (A i.1 i.2)
    · rw [logSuccess_exact _ (h i.1 i.2 g)]
      exact (success_le _).trans (le_add_of_nonneg_right (by positivity))
    · exact (le_of_not_ge g).trans (le_add_of_nonneg_left (logSuccess_nn _))
  calc
    _ ≤ ∑ i : L.Public, μ.mass i * (logSuccess (B i.1 i.2) + 1 / (k : ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (μ.nn i)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.total, one_mul, dlAvg]

end Level

/-! ## Polynomial budgets and families

The size predicates below are abstract. The hypotheses describe compilation
of specific functions for *arbitrary* hardwired strings and tapes. They
assert no success probabilities or choice of good advice. The overhead
may be any polynomial covering elementary group operations, validation,
comparison, lookup, and the earlier exact oracle algorithm's unrolling.
-/

def Poly (f : ℕ → ℕ) : Prop :=
  ∃ P : Polynomial ℕ, ∀ n, f n ≤ P.eval n

theorem poly_const (c : ℕ) : Poly (fun _ => c) :=
  ⟨Polynomial.C c, fun n => by simp⟩

theorem Poly.add {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun n => f n + g n) := by
  obtain ⟨P, hp⟩ := hf
  obtain ⟨Q, hq⟩ := hg
  refine ⟨P + Q, fun n => ?_⟩
  rw [Polynomial.eval_add]
  exact Nat.add_le_add (hp n) (hq n)

theorem Poly.mul {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun n => f n * g n) := by
  obtain ⟨P, hp⟩ := hf
  obtain ⟨Q, hq⟩ := hg
  refine ⟨P * Q, fun n => ?_⟩
  rw [Polynomial.eval_mul]
  exact Nat.mul_le_mul (hp n) (hq n)

def work (k b : ℕ) := rounds k b + 2*k + 1

/-- Linear solver copies, quadratic equality comparisons, or enumeration. -/
def boostCost (orders overhead k b s : ℕ) :=
  orders * (work k b * s + work k b * work k b * overhead)

def runCost (orders overhead bits s : ℕ) :=
  orders * (4*bits + overhead * (s+1))

theorem poly_work {k b : ℕ → ℕ} (hk : Poly k) (hb : Poly b) :
    Poly (fun n => work (k n) (b n)) :=
  ((((poly_const 12).mul hk).mul (hb.add (poly_const 1))).add
    ((poly_const 2).mul hk)).add (poly_const 1)

open Level

structure CircuitModel (L : ℕ → Level) (R : ∀ n, (L n).Reduction) where
  cdh : ∀ n, ℕ → (L n).CDH → Prop
  dl : ∀ n, ℕ → (L n).DL → Prop
  overhead : ℕ → ℕ
  overheadPoly : Poly overhead
  ordersPoly : Poly (fun n => Fintype.card (L n).O)
  bitsPoly : Poly (fun n => (R n).bits)
  testsPoly : Poly (fun n => (L n).b)
  compileBoost : ∀ n s k (A : (L n).CDH) (t : (L n).Tapes),
    cdh n s A → (∀ o, (t o).length ≤ rounds k (L n).b) →
    cdh n (boostCost (Fintype.card (L n).O) (overhead n) k (L n).b s)
      (boost k t A)
  compileRun : ∀ n s (A : (L n).CDH) (a : (L n).Advice),
    cdh n s A → (∀ o, (a o).length ≤ 4 * (R n).bits) →
    dl n (runCost (Fintype.card (L n).O) (overhead n) (R n).bits s)
      (compose (R n) a A)
  compileReverse : ∀ n s (B : (L n).DL), dl n s B →
    cdh n (s + overhead n) (backwards B)

section Families

variable {L : ℕ → Level} {R : ∀ n, (L n).Reduction}
variable (C : CircuitModel L R)

def SmallCDH (A : ∀ n, (L n).CDH) : Prop :=
  ∃ s : ℕ → ℕ, Poly s ∧ ∀ n, C.cdh n (s n) (A n)

def SmallDL (B : ∀ n, (L n).DL) : Prop :=
  ∃ s : ℕ → ℕ, Poly s ∧ ∀ n, C.dl n (s n) (B n)

theorem poly_boost {s k : ℕ → ℕ} (hs : Poly s) (hk : Poly k) :
    Poly (fun n => boostCost (Fintype.card (L n).O) (C.overhead n)
      (k n) (L n).b (s n)) := by
  have hw := poly_work hk C.testsPoly
  exact C.ordersPoly.mul ((hw.mul hs).add ((hw.mul hw).mul C.overheadPoly))

theorem poly_run {s : ℕ → ℕ} (hs : Poly s) :
    Poly (fun n => runCost (Fintype.card (L n).O) (C.overhead n) (R n).bits (s n)) :=
  C.ordersPoly.mul (((poly_const 4).mul C.bitsPoly).add
    (C.overheadPoly.mul (hs.add (poly_const 1))))

theorem exact_reduction (A : ∀ n, (L n).CDH) (hA : SmallCDH C A)
    (hex : ∀ n o d, A n o d = target) :
    ∃ B : ∀ n, (L n).DL, SmallDL C B ∧ ∀ n o d x, B n o d x = x := by
  obtain ⟨s, hs, hc⟩ := hA
  choose a ha using fun n => exact_table (R n)
  refine ⟨fun n => compose (R n) (a n) (A n),
    ⟨_, poly_run C hs, fun n => ?_⟩, fun n => (ha n).2 (A n) (hex n)⟩
  exact C.compileRun n (s n) (A n) (a n) (hc n) (fun o => ((ha n).1 o).1)

/-- The tape is fixed before sampling. The same family works for all laws. -/
theorem all_good_inputs (A : ∀ n, (L n).CDH) (hA : SmallCDH C A)
    (k : ℕ → ℕ) (hk : Poly k) (hpos : ∀ n, 0 < k n) :
    ∃ B : ∀ n, (L n).DL, SmallDL C B ∧ ∀ n, SolvesGood (k n) (A n) (B n) := by
  obtain ⟨s, hs, hc⟩ := hA
  choose a t ht using fun n => fix_tapes (R n) (A n) (k n) (hpos n)
  refine ⟨fun n => compose (R n) (a n) (boost (k n) (t n) (A n)),
    ⟨_, poly_run C (poly_boost C hs hk), fun n => ?_⟩, fun n => (ht n).2.2⟩
  exact C.compileRun n _ _ (a n)
    (C.compileBoost n (s n) (k n) (A n) (t n) (hc n) (ht n).2.1)
    (fun o => ((ht n).1 o).1)

/-- In particular, choose one fixed description at each parameter. -/
theorem fixed_group (A : ∀ n, (L n).CDH) (hA : SmallCDH C A)
    (k : ℕ → ℕ) (hk : Poly k) (hpos : ∀ n, 0 < k n)
    (g : ∀ n, (L n).Public) :
    ∃ B : ∀ n, (L n).DL, SmallDL C B ∧
      ∀ n, 1 / (k n : ℝ) ≤ success (A n (g n).1 (g n).2) →
        ∀ x, B n (g n).1 (g n).2 x = x := by
  obtain ⟨B, hb, h⟩ := all_good_inputs C A hA k hk hpos
  exact ⟨B, hb, fun n => h n (g n).1 (g n).2⟩

theorem backwards_small (B : ∀ n, (L n).DL) (hB : SmallDL C B) :
    SmallCDH C (fun n => backwards (B n)) := by
  obtain ⟨s, hs, hc⟩ := hB
  exact ⟨_, hs.add C.overheadPoly, fun n => C.compileReverse n (s n) (B n) (hc n)⟩

/-- Arbitrarily large parameters with an inverse-polynomial lower bound. -/
def Nonnegligible (f : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℕ, Poly p ∧ (∀ n, 0 < p n) ∧
    ∀ N : ℕ, ∃ n ≥ N, 1 / (p n : ℝ) ≤ f n

theorem half_threshold {p : ℕ} (hp : 0 < p) {x y : ℝ}
    (hx : 1 / (p : ℝ) ≤ x) (hgap : x ≤ y + 1 / ((2*p : ℕ) : ℝ)) :
    1 / ((2*p : ℕ) : ℝ) ≤ y := by
  have he : 1 / (p : ℝ) = 2 * (1 / ((2*p : ℕ) : ℝ)) := by
    push_cast
    field_simp <;> ring
  rw [he] at hx
  linarith

/-- Non-uniform average-case equivalence, relative to the exact reduction
and the circuit compilation interface above. -/
theorem nonuniform_equivalence (μ : ∀ n, (L n).Law) :
    (∃ A : ∀ n, (L n).CDH, SmallCDH C A ∧
      Nonnegligible (fun n => cdhAvg (μ n) (A n))) ↔
    (∃ B : ∀ n, (L n).DL, SmallDL C B ∧
      Nonnegligible (fun n => dlAvg (μ n) (B n))) := by
  constructor
  · rintro ⟨A, hA, p, hp, hpos, hoften⟩
    have hk := (poly_const 2).mul hp
    have hkpos : ∀ n, 0 < 2 * p n := fun n => Nat.mul_pos (by decide) (hpos n)
    obtain ⟨B, hB, hgood⟩ := all_good_inputs C A hA _ hk hkpos
    refine ⟨B, hB, _, hk, hkpos, fun N => ?_⟩
    obtain ⟨n, hn, h⟩ := hoften N
    exact ⟨n, hn, half_threshold (hpos n) h
      (average_gap (μ n) _ (A n) (B n) (hgood n))⟩
  · rintro ⟨B, hB, p, hp, hpos, hoften⟩
    refine ⟨fun n => backwards (B n), backwards_small C B hB,
      p, hp, hpos, fun N => ?_⟩
    obtain ⟨n, hn, h⟩ := hoften N
    exact ⟨n, hn, h.trans (converse (μ n) (B n))⟩

end Families
end Nonuniform
end

#print axioms Nonuniform.common_tape
#print axioms Nonuniform.exact_reduction
#print axioms Nonuniform.fixed_group
#print axioms Nonuniform.nonuniform_equivalence
