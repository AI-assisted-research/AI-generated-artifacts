import Countdown

/-! Trial division in the public register language. Count divisors from
n down to 1. This is used only for the small numbers up to ℓ⁴. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs
open Finset

def tally (n i : ℕ) := (n.divisors.filter (fun q => i < q)).card

theorem tally_start (n : ℕ) : tally n n = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro q hq
  obtain ⟨hd,hlt⟩ := mem_filter.mp hq
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
  exact hlt.not_ge (Nat.le_of_dvd (by omega) hd)

theorem tally_end (n : ℕ) : tally n 0 = n.divisors.card := by
  unfold tally
  rw [filter_true_of_mem]
  exact fun q hq => Nat.pos_of_mem_divisors hq

theorem tally_bound (n i : ℕ) : tally n i ≤ n := by
  have hh : n.divisors ⊆ Icc 1 n := by
    intro q hq
    have hu := Nat.mem_divisors.mp hq
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq,Nat.le_of_dvd (Nat.pos_of_ne_zero hu.2) hu.1⟩
  have ht := card_le_card hh
  rw [Nat.card_Icc] at ht
  exact (card_filter_le _ _).trans (by omega)

theorem tally_step {i n : ℕ} (hi : i < n) :
    tally n i = if 0 = n%(i+1) then tally n (i+1)+1 else tally n (i+1) := by
  unfold tally
  split_ifs with h
  · have he : n.divisors.filter (fun q => i < q) =
        insert (i+1) (n.divisors.filter (fun q => i+1 < q)) := by
      have hh : i+1 ∈ n.divisors := Nat.mem_divisors.mpr
        ⟨Nat.dvd_iff_mod_eq_zero.mpr h.symm, by omega⟩
      ext q
      simp only [mem_filter,mem_insert]
      by_cases hq : q = i+1
      · subst q; simp [hh]
      · simp only [hq,false_or,show i < q ↔ i+1 < q by omega]
    rw [he,card_insert_of_notMem (by simp)]
  · have he : n.divisors.filter (fun q => i < q) =
        n.divisors.filter (fun q => i+1 < q) := by
      ext q
      simp only [mem_filter]
      by_cases hq : q = i+1
      · subst q
        have hh : i+1 ∉ n.divisors := fun he =>
          h (Nat.dvd_iff_mod_eq_zero.mp (Nat.mem_divisors.mp he).1).symm
        simp [hh]
      · simp only [show i < q ↔ i+1 < q by omega]
    rw [he]

theorem tally_prime (n : ℕ) : tally n 0 = 2 ↔ n.Prime := by
  rw [tally_end]
  constructor
  · intro hn
    have h : 2 ≤ n := by
      have ht := tally_bound n 0
      rw [tally_end] at ht
      omega
    have hs : ({1,n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      rcases mem_insert.mp hx with he|he
      · exact Nat.mem_divisors.mpr ⟨he ▸ one_dvd _,by omega⟩
      · rw [mem_singleton] at he
        subst x
        exact Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
    have he := eq_of_subset_of_card_le hs (by simp [hn,show 1 ≠ n by omega])
    rw [Nat.prime_def]
    refine ⟨h,?_⟩
    intro m hm
    have hh := Nat.mem_divisors.mpr ⟨hm,by omega⟩
    simpa [← he] using hh
  · intro h
    rw [h.divisors]
    simp [h.ne_one.symm]

def testStep := (((((pick 0).seq (pick 3)).seq reduce).seq under).seq
  (write 3 false)).seq (conditional countBody (pass 0))

theorem testStep_ok {i n : ℕ} (hi : i < n) (r : File) :
    BitEffect testStep (atRest ((i+1).bits::(tally n (i+1)).bits::n.bits::r))
      (atRest ((i+1).bits::(tally n i).bits::n.bits::r)) (2400*(n+1)^2) := by
  let k := tally n (i+1)
  let s := (i+1).bits::k.bits::n.bits::r
  have hb : (i+1).bits.length ≤ n := (length_bits _).trans hi
  have hk : k ≤ n := tally_bound _ _
  have hu : k.bits.length ≤ n := (length_bits _).trans hk
  have hm : (n%(i+1)).bits.length ≤ n := (length_bits _).trans (Nat.mod_le _ _)
  have he : BitEffect (if 0 = n%(i+1) then countBody else pass 0) (atRest s)
      (atRest ((i+1).bits::(tally n i).bits::n.bits::r)) (80*(n+1)) := by
    rw [tally_step hi]
    split_ifs
    · exact (countBody_ok k (i+1).bits (n.bits::r)).mono (by omega)
    · exact (pass_ok (atRest s) 0).mono (by omega)
  have hc := conditional_ok 0 (n%(i+1)) s he
  have hw := write_ok 3 false (atRest ((n%(i+1)).bits::s))
  unfold atRest at hw
  rw [set3] at hw
  have h₁ := pick_ok [] (i+1).bits (k.bits::n.bits::r)
  have h₂ := pick_ok [(i+1).bits,(i+1).bits,k.bits] n.bits r
  have h₃ := reduce_ok n (i+1) (by omega) s
  have h₄ := under_ok (n%(i+1)).bits (i+1).bits s
  have ht := (((((h₁.seq h₂).seq h₃).seq h₄).seq hw).seq hc)
  simp only [load, show (0:ℕ).bits = [] by rfl,List.length_nil] at ht
  apply ht.mono
  have hl := length_bits n
  have hh := Nat.pow_le_pow_left (by omega : n.bits.length+(i+1).bits.length+1 ≤ 2*(n+1)) 2
  nlinarith

def countDivisors := ((pick 0).seq insertZero).seq (countdown testStep)

theorem countDivisors_ok (n : ℕ) (r : File) :
    BitEffect countDivisors (atRest (n.bits::r)) (atRest ((tally n 0).bits::n.bits::r))
      (2700*(n+1)^3) := by
  have hl := countdown_ok (fun i => (tally n i).bits::n.bits::r) n (2400*(n+1)^2)
    (fun _ hi => testStep_ok hi r)
  rw [tally_start] at hl
  have ht := ((pick_ok [] n.bits r).seq (insert_zero n.bits (n.bits::r))).seq hl
  simp only [load] at ht
  apply ht.mono
  nlinarith [length_bits n,Nat.zero_le (n^3)]

#print axioms countDivisors_ok
end CDHDLog.Machine.Public.Bits.Regs
