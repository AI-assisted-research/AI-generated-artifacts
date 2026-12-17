import Concentration

/-! Symmetry and acceptance probability of binary rejection sampling, PDF p. 10. -/
noncomputable section
namespace CDHDLog.Online
open Nonuniform
open scoped Classical

variable {n r : ℕ}

theorem sample_valid {s : Draw n r} {a : ℕ} (h : sample s = some a) : a < n :=
  of_decide_eq_true (List.find?_some (p := fun k : ℕ => decide (k < n)) (a := a) h)

theorem sample_equal (i j : Fin n) :
    mean (fun s : Draw n r => hit (sample s = some i.val)) =
    mean (fun s : Draw n r => hit (sample s = some j.val)) := by
  let h : n ≤ 2 ^ ell n := Nat.le_pow_clog (by decide : 1 < 2) n
  let e := Equiv.swap (i.castLE h) (j.castLE h)
  let E := Equiv.arrowCongr (Equiv.refl (Fin r)) e
  have preserve (k : Fin (2 ^ ell n)) : (e k).val < n ↔ k.val < n := by
    by_cases hi : k = i.castLE h
    · simp [hi, e]
    by_cases hj : k = j.castLE h
    · simp [hj, e]
    rw [show e k = k from Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [← mean_equiv E (fun s => hit (sample s = some j.val))]
  apply congrArg mean
  funext s
  have he : List.ofFn (fun k => (E s k).val) =
      (List.ofFn s).map (fun k => (e k).val) := by rw [List.map_ofFn]; rfl
  have hs : List.ofFn (fun k => (s k).val) = (List.ofFn s).map Fin.val := by rw [List.map_ofFn]; rfl
  unfold sample
  rw [he, hs, List.find?_map, List.find?_map]
  have hp : (fun a : ℕ => decide (a < n)) ∘ (fun k => (e k).val) =
      (fun a : ℕ => decide (a < n)) ∘ (Fin.val : Fin (2 ^ ell n) → ℕ) := by
    funext k
    simp [preserve]
  rw [hp]
  cases (List.ofFn s).find? ((fun a => decide (a < n)) ∘ Fin.val) with
  | none => simp
  | some k =>
    have iffval : (e k).val = j.val ↔ k.val = i.val := by
      change (e k).val = (j.castLE h).val ↔ k.val = (i.castLE h).val
      rw [← Fin.ext_iff, ← Fin.ext_iff, ← e.injective.eq_iff (a := k) (b := i.castLE h)]
      simp [e]
    simp [iffval]

def pass (n r : ℕ) := mean (fun s : Draw n r => hit (sample s ≠ none))

theorem pass_lower (hn : 0 < n) :
    1 - 1 / (2 : ℝ)^r ≤ pass n r := by
  have he : pass n r = 1 - mean (fun s : Draw n r => hit (sample s = none)) := by
    unfold pass
    rw [← mean_const (X := Draw n r) 1, ← mean_sub]
    apply congrArg mean
    funext s
    by_cases h : sample s = none <;> simp [h, hit]
  rw [he]
  apply sub_le_sub_left
  have ind (s : Draw n r) : hit (sample s = none) = if sample s = none then 1 else 0 := by
    by_cases h : sample s = none <;> simp [h, hit]
  unfold mean
  simp_rw [ind]
  rw [Finset.sum_boole (fun s : Draw n r => sample s = none), ← Fintype.card_subtype, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact_mod_cast rejection_count n r hn

theorem sample_mean (hn : 0 < n) (f : Option ℕ → ℝ) (hf : f none = 0) :
    mean (fun s : Draw n r => f (sample s)) =
      pass n r * mean (fun i : Fin n => f (some i.val)) := by
  let j : Fin n := ⟨0, hn⟩
  let m := mean (fun s : Draw n r => hit (sample s = some j.val))
  have eq (g : Option ℕ → ℝ) (hg : g none = 0) :
      mean (fun s : Draw n r => g (sample s)) =
        (∑ i : Fin n, g (some i.val)) * m := by
    have hex (s : Draw n r) : g (sample s) =
        ∑ i : Fin n, g (some i.val) * hit (sample s = some i.val) := by
      cases h : sample s with
      | none => simp [hg, hit]
      | some a =>
        let k : Fin n := ⟨a, sample_valid h⟩
        rw [Finset.sum_eq_single k]
        · simp [k, hit]
        · intro i _ hi
          have ha : a ≠ i.val := fun e => hi (Fin.ext e.symm)
          simp [hit, ha]
        · simp
    simp_rw [hex]
    rw [mean_sum (fun (s : Draw n r) (i : Fin n) => g (some i.val) * hit (sample s = some i.val)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mean_mul, sample_equal (r := r) i j]
  have hpass := eq (fun v => hit (v ≠ none)) (by simp [hit])
  change pass n r = (∑ i : Fin n, hit (some i.val ≠ none)) * m at hpass
  simp [hit] at hpass
  rw [eq f hf, hpass]
  unfold mean
  rw [Fintype.card_fin]
  field_simp

variable {p : ℕ} [Fact p.Prime] {Coins : Type} [Fintype Coins] [Nonempty Coins]

def toUnit (a : Fin (p - 1)) : (ZMod p)ˣ :=
  Units.mk0 ((a.val + 1 : ℕ) : ZMod p) (by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
    omega)

def unitEquiv (p : ℕ) [Fact p.Prime] : Fin (p - 1) ≃ (ZMod p)ˣ :=
  Equiv.ofBijective toUnit (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_fin, Fintype.card_units, ZMod.card]⟩
    intro i j h
    have he := congrArg (fun u : (ZMod p)ˣ => ZMod.val (u : ZMod p)) h
    change ZMod.val ((i.val + 1 : ℕ) : ZMod p) = ZMod.val ((j.val + 1 : ℕ) : ZMod p) at he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at he
    exact Fin.ext (by omega))

def resEquiv (p : ℕ) [Fact p.Prime] : Fin p ≃ ZMod p :=
  Equiv.ofBijective (fun i => (i.val : ZMod p)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_fin, ZMod.card]⟩
    intro i j h
    have he := congrArg ZMod.val h
    simp only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at he
    exact Fin.ext he)

theorem mean_transport {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  unfold mean
  rw [e.sum_comp, Fintype.card_congr e]

def accept3 (p r : ℕ) := pass (p-1) r * (pass p r * pass p r)

theorem draw_mean (f : Option ℕ → Option ℕ → Option ℕ → Coins → ℝ)
    (h₁ : ∀ c d w, f none c d w = 0)
    (h₂ : ∀ a d w, f a none d w = 0)
    (h₃ : ∀ a c w, f a c none w = 0) :
    mean (fun s : Tape p r Coins =>
      f (sample s.1) (sample s.2.1) (sample s.2.2.1) s.2.2.2) =
    accept3 p r * mean (fun a : Fin (p-1) => mean (fun c : Fin p => mean (fun d : Fin p =>
      mean (fun w => f (some a.val) (some c.val) (some d.val) w)))) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [mean_prod (X := Draw (p-1) r), sample_mean (by omega : 0 < p-1)
    (fun a => mean (fun s : Draw p r × Draw p r × Coins =>
      f a (sample s.1) (sample s.2.1) s.2.2)) (by simp [h₁, mean_const])]
  unfold accept3
  rw [mul_assoc]
  congr 1
  rw [← mean_mul]
  apply congrArg mean
  funext a
  rw [mean_prod (X := Draw p r), sample_mean (by omega : 0 < p)
    (fun c => mean (fun s : Draw p r × Coins =>
      f (some a.val) c (sample s.1) s.2)) (by simp [h₂, mean_const])]
  rw [mul_assoc]
  congr 1
  rw [← mean_mul]
  apply congrArg mean
  funext c
  rw [mean_prod (X := Draw p r), sample_mean (by omega : 0 < p)
    (fun d => mean (fun w => f (some a.val) (some c.val) d w)) (by simp [h₃, mean_const])]

/-- Every successful trial is exactly uniform in its nonzero multiplier
and shifts, with independent solver coins. -/
theorem vote_mean (A : Coins → Solver (ZMod p)) (x : Pair (ZMod p))
    (g : Option (ZMod p) → ℝ) (hg : g none = 0) :
    mean (fun s : Tape p r Coins => g (vote A x s)) =
      accept3 p r * mean (fun s : Coins × Seed (ZMod p) => g (some (candidate (A s.1) x s.2))) := by
  let f := fun (a c d : Option ℕ) (w : Coins) => g (do
    let i ← a
    let j ← c
    let k ← d
    let u := ((i+1 : ℕ) : ZMod p)
    if h : u ≠ 0 then return candidate (A w) x (Units.mk0 u h, j, k)
    else none)
  have he := draw_mean (p := p) (r := r) f (fun _ _ _ => hg)
    (by intro a d w; cases a <;> exact hg)
    (by intro a c w; cases a <;> cases c <;> exact hg)
  refine he.trans ?_
  congr 1
  let G (u : (ZMod p)ˣ) (j k : ZMod p) := mean (fun w => g (some (candidate (A w) x (u,j,k))))
  have hf (a : Fin (p-1)) (c d : Fin p) (w : Coins) :
      f (some a.val) (some c.val) (some d.val) w =
        g (some (candidate (A w) x (unitEquiv p a, resEquiv p c, resEquiv p d))) := by
    have hu : ((a.val + 1 : ℕ) : ZMod p) ≠ 0 := (toUnit a).ne_zero
    change g (if h : ((a.val + 1 : ℕ) : ZMod p) ≠ 0 then some (candidate (A w) x (Units.mk0 _ h, c.val, d.val)) else none) = _
    rw [dite_eq_left hu]
    rfl
  calc
    _ = mean (fun a => mean (fun c => mean (fun d =>
          G (unitEquiv p a) (resEquiv p c) (resEquiv p d)))) := by simp_rw [hf]; rfl
    _ = mean (fun u => mean (fun j => mean (fun k => G u j k))) := by
      simp_rw [mean_transport (resEquiv p) (G _ _)]
      rw [mean_transport (unitEquiv p) (fun u => mean (fun c => mean (fun k => G u (resEquiv p c) k)))]
      exact congrArg mean (funext fun u => mean_transport (resEquiv p) (fun j => mean (fun k => G u j k)))
    _ = _ := by
      rw [mean_prod (X := Coins), mean_swap (X := Coins)]
      rw [mean_prod (X := (ZMod p)ˣ)]
      exact congrArg mean (funext fun u => (mean_prod (X := ZMod p) (Y := ZMod p)
        (fun s => G u s.1 s.2)).symm)

#print axioms vote_mean
end CDHDLog.Online
