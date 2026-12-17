import Distinct

/-! Distinct prime draws, equation (2). Deleting one available prime gives
a short recurrence for the transform at all subset sizes. -/
noncomputable section
namespace CDHDLog.LocalMass
open Finset

def E (v : ℕ → ℂ) (S : Finset ℕ) (n : ℕ) :=
  (n.factorial : ℂ) * ∑ T ∈ S.powersetCard n, ∏ i ∈ T, v i

theorem E_zero (v : ℕ → ℂ) (S : Finset ℕ) : E v S 0 = 1 := by
  simp [E]

theorem E_add (v : ℕ → ℂ) {S : Finset ℕ} {q : ℕ} (h : q ∉ S) (n : ℕ) :
    E v (insert q S) (n+1) = E v S (n+1) + (n+1:ℂ) * v q * E v S n := by
  have hn : ∀ T ∈ S.powersetCard n, q ∉ T :=
    fun T hT hh => h ((mem_powersetCard.mp hT).1 hh)
  have hd : Disjoint (S.powersetCard (n+1)) ((S.powersetCard n).image (insert q)) := by
    refine disjoint_left.mpr ?_
    intro T hT ht
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
    exact h ((mem_powersetCard.mp hT).1 (mem_insert_self _ _))
  have hi : Set.InjOn (insert q) (↑(S.powersetCard n) : Set (Finset ℕ)) := by
    intro T hT U hU hEq
    have := congrArg (fun A : Finset ℕ => A.erase q) hEq
    simpa [erase_insert (hn _ hT),erase_insert (hn _ hU)] using this
  have hp : ∑ T ∈ S.powersetCard n, ∏ i ∈ insert q T, v i =
      v q * ∑ T ∈ S.powersetCard n, ∏ i ∈ T, v i := by
    rw [mul_sum]
    exact sum_congr rfl fun T hT => prod_insert (hn _ hT)
  unfold E
  rw [powersetCard_succ_insert h, sum_union hd,sum_image hi,hp,Nat.factorial_succ]
  push_cast
  ring

theorem E_erase (v : ℕ → ℂ) {S : Finset ℕ} {q : ℕ} (h : q ∈ S) (n : ℕ) :
    E v S n - E v (S.erase q) n = (n:ℂ) * v q * E v (S.erase q) (n-1) := by
  cases n with
  | zero => simp [E_zero]
  | succ n =>
    have hh := E_add v (notMem_erase q S) n
    rw [insert_erase h] at hh
    rw [hh]
    simp

theorem E_succ (v : ℕ → ℂ) (S : Finset ℕ) (n : ℕ) :
    E v S (n+1) = ∑ q ∈ S, v q * E v (S.erase q) n := by
  have ht : ∑ T ∈ S.powersetCard (n+1), ∑ _q ∈ T, ∏ i ∈ T, v i =
      ∑ q ∈ S, ∑ T ∈ (S.erase q).powersetCard n, v q * ∏ i ∈ T, v i := by
    rw [sum_sigma',sum_sigma']
    refine sum_bij' (fun x _ => ⟨x.2, x.1.erase x.2⟩) (fun x _ => ⟨insert x.1 x.2,x.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨T,q⟩ hx
      obtain ⟨hT,hq⟩ := mem_sigma.mp hx
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hT
      exact mem_sigma.mpr ⟨hsub hq, mem_powersetCard.mpr ⟨erase_subset_erase _ hsub,
        by simpa [hc] using card_erase_of_mem hq⟩⟩
    · rintro ⟨q,T⟩ hx
      obtain ⟨hq,hT⟩ := mem_sigma.mp hx
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hT
      have hn : q ∉ T := fun h => notMem_erase _ _ (hsub h)
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hq (hsub.trans (erase_subset _ _)), by rw [card_insert_of_notMem hn,hc]⟩,
        mem_insert_self _ _⟩
    · rintro ⟨T,q⟩ hx
      have hq : q ∈ T := (mem_sigma.mp hx).2
      simp [insert_erase hq]
    · rintro ⟨q,T⟩ hx
      have hn : q ∉ T := fun h => notMem_erase _ _ ((mem_powersetCard.mp (mem_sigma.mp hx).2).1 h)
      simp [erase_insert hn]
    · rintro ⟨T,q⟩ hx
      have hq : q ∈ T := (mem_sigma.mp hx).2
      exact (mul_prod_erase T v hq).symm
  have hu : ∑ T ∈ S.powersetCard (n+1), ∑ _q ∈ T, ∏ i ∈ T, v i =
      (n+1:ℂ) * ∑ T ∈ S.powersetCard (n+1), ∏ i ∈ T, v i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro T hT
    simp [sum_const,(mem_powersetCard.mp hT).2]
  rw [hu] at ht
  unfold E
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm ((n:ℂ)+1),mul_assoc,ht,mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [← mul_sum]
  ring

theorem F_eq_E (w : ℝ → ℝ) (L t : ℝ) : F w L t = E (z w L t) (primes L) (k L) :=
  distinct_transform w L t

#print axioms E_succ
#print axioms E_erase
end CDHDLog.LocalMass
