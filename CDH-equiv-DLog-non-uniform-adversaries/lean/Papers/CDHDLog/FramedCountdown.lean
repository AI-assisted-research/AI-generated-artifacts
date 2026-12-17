import Countdown
import Framed

/-! Countdown at varying oracle cost. The cumulative bound only increases
on iterations in which a hidden computation actually runs. -/
noncomputable section
namespace CDHDLog.Machine.Public
open Bits Bits.Regs
variable {p : ℕ} [Fact p.Prime] {P : Presentation p}

theorem Framed.countdown_ok (R : ℕ → File) (xs ys : List P.G) (n C : ℕ)
    (queries : ℕ → ℕ) {body : Fragment}
    (iteration : ∀ i < n, Framed P body ⟨atRest ((i+1).bits::R (i+1)),xs,ys⟩
      ⟨atRest ((i+1).bits::R i),xs,ys⟩ C (queries (i+1))) :
    Framed P (countdown body) ⟨atRest (n.bits::R n),xs,ys⟩ ⟨atRest (R 0),xs,ys⟩
      (n*(2+C+70*n)+3) (∑ i ∈ Finset.range n, queries (i+1)) := by
  have hh (k : ℕ) (hk : k ≤ n) :
      Framed P (countdown body) ⟨atRest (k.bits::R k),xs,ys⟩ ⟨atRest (R 0),xs,ys⟩
        (k*(2+C+70*n)+3) (∑ i ∈ Finset.range k, queries (i+1)) := by
    induction k with
    | zero =>
      rw [zero_mul,zero_add,Finset.range_zero,Finset.sum_empty]
      apply Framed.exit (bit:=false) (rest:=encode (R 0)) (t:=2) rfl rfl
      simp only [atRest,set3]
      exact Framed.bit (pass_ok _ _) _ _
    | succ k ih =>
      have hn : (k+1).bits.reverse ≠ [] := by
        intro he
        rw [List.reverse_eq_nil_iff] at he
        have h : k+1 < 2 ^ 0 := Nat.size_le.mp (by rw [← Nat.size_eq_bits_len,he]; exact le_rfl)
        omega
      obtain ⟨b,a,ha⟩ := List.exists_cons_of_ne_nil hn
      let tail := b::(tagged a ++ false::encode (R (k+1)))
      have ht : encode ((k+1).bits::R (k+1)) = true::tail := by
        simp [encode,store,ha,tagged,tail]
      have hw := write_ok 3 true (words [] [] [] tail)
      rw [set3] at hw
      have hw' : BitEffect (write 3 true) (words [] [] [] tail) (atRest ((k+1).bits::R (k+1))) 1 := by
        unfold atRest
        rw [ht]
        exact hw
      rw [Nat.succ_mul,show k*(2+C+70*n)+(2+C+70*n)+3 =
        1+((1+C+70*n)+(k*(2+C+70*n)+3)) by omega,Finset.sum_range_succ,
        add_comm _ (queries (k+1))]
      apply Framed.repeat_step (bit:=true) (rest:=tail) (t:=1+C+70*n) ht rfl _ (ih (by omega))
      simp only [atRest,set3,ite_true]
      have hd := (decrement_ok k (R k)).mono (by omega : 70*(k+1) ≤ 70*n)
      have hh := ((Framed.bit hw' xs ys).seq (iteration k hk)).seq (Framed.bit hd xs ys)
      rw [zero_add,add_zero] at hh
      exact hh
  exact hh n le_rfl

#print axioms Framed.countdown_ok
end CDHDLog.Machine.Public
