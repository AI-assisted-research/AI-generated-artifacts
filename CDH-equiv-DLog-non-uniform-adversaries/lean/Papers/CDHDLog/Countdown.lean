import Prepare
import PowBase

/-! A bounded descending register loop. The body receives the current
positive counter and must restore it before the automatic decrement. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def decrement := unitWord.seq diff

theorem decrement_ok (i : ℕ) (r : File) :
    BitEffect decrement (atRest ((i+1).bits::r)) (atRest (i.bits::r))
      (70*(i+1)) := by
  have hh := (unit_word [] ((i+1).bits::r)).seq (diff_ok 1 (i+1) r)
  rw [Nat.add_sub_cancel,show (1:ℕ).bits.length = 1 by decide] at hh
  exact hh.mono (by have := length_bits (i+1); omega)

def countdown (body : Fragment) := branch 3 id fun b =>
  if b then ((write 3 true).seq body).seq decrement else pass 0

theorem countdown_ok (R : ℕ → File) (n C : ℕ) {body : Fragment}
    (iteration : ∀ i < n, BitEffect body (atRest ((i+1).bits::R (i+1)))
      (atRest ((i+1).bits::R i)) C) :
    BitEffect (countdown body) (atRest (n.bits::R n)) (atRest (R 0))
      (n*(2+C+70*n)+3) := by
  have hh (k : ℕ) (hk : k ≤ n) :
      BitEffect (countdown body) (atRest (k.bits::R k)) (atRest (R 0))
        (k*(2+C+70*n)+3) := by
    induction k with
    | zero =>
      rw [zero_mul,zero_add]
      apply exit (bit:=false) (tail:=encode (R 0)) (t:=2) rfl rfl
      unfold atRest
      rw [set3]
      exact pass_ok _ _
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
        1+((1+C+70*n)+(k*(2+C+70*n)+3)) by omega]
      apply repeat_step (bit:=true) (tail:=tail) (t:=1+C+70*n) ht rfl _ (ih (by omega))
      unfold atRest
      rw [set3]
      exact ((hw'.seq (iteration k hk)).seq ((decrement_ok k _).mono (by omega : 70*(k+1) ≤ 70*n)))
  exact hh n le_rfl

#print axioms countdown_ok
end CDHDLog.Machine.Public.Bits.Regs
