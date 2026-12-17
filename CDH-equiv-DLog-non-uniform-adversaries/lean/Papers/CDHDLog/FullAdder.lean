import Increment
import Dispatch

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Public full-adder transition on canonical binary words. A missing
second input bit is interpreted as zero.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits

def words (a b c d : List Bool) : Stacks := ![a,b,c,d]
variable (a b c d l : List Bool)
theorem set0 : Function.update (words a b c d) (0 : Tape) l = words l b c d := by
  funext k; fin_cases k <;> rfl
theorem set1 : Function.update (words a b c d) (1 : Tape) l = words a l c d := by
  funext k; fin_cases k <;> rfl
theorem set2 : Function.update (words a b c d) (2 : Tape) l = words a b l d := by
  funext k; fin_cases k <;> rfl
theorem set3 : Function.update (words a b c d) (3 : Tape) l = words a b c l := by
  funext k; fin_cases k <;> rfl

theorem digits_split (n : ℕ) :
    n.bits.head?.getD false = n.bodd ∧ n.bits.tail = n.div2.bits := by
  induction n using Nat.binaryRec' with
  | zero => exact ⟨rfl,rfl⟩
  | bit a n hn => rw [Nat.bits_append_bit n a hn,Nat.bodd_bit,Nat.div2_bit]; exact ⟨rfl,rfl⟩

namespace Adder

def low (x y z : Bool) := xor (xor x y) z
def high (x y z : Bool) := (x && y) || (x && z) || (y && z)

theorem split (x : Bool) (m : ℕ) (hm : m = 0 → x = true) (n : ℕ) (z : Bool) :
    (Nat.bit x m + n + z.toNat).bits =
      low x n.bodd z :: (m+n.div2+(high x n.bodd z).toNat).bits := by
  have he : Nat.bit x m + n + z.toNat =
      Nat.bit (low x n.bodd z) (m+n.div2+(high x n.bodd z).toNat) := by
    have hn := Nat.bodd_add_div2 n
    rw [Nat.bit_val,Nat.bit_val]
    cases x <;> cases z <;> cases h : n.bodd <;> rw [h] at hn <;>
      simp [low,high] at hn ⊢ <;> omega
  rw [he,Nat.bits_append_bit]
  intro hz
  have : x = true := hm (by omega)
  subst x
  cases h : n.bodd <;> cases z <;> simp [h,high,low] at hz ⊢

def step (x : Bool) : Fragment :=
  dispatch 1 fun y =>
    dispatch 3 fun z =>
      (write 2 (low x (y.getD false) (z.getD false))).seq
        (write 3 (high x (y.getD false) (z.getD false)))

theorem step_ok (x : Bool) (a : List Bool) (n : ℕ) (c : List Bool) (z : Bool) (tail : List Bool) :
    BitEffect (step x) (words a n.bits c (z::tail))
      (words a n.div2.bits (low x n.bodd z :: c) (high x n.bodd z::tail)) 4 := by
  apply dispatch_ok (t := 3)
  change BitEffect (dispatch 3 _) (Function.update (words a n.bits c (z::tail)) (1:Tape) n.bits.tail) _ _
  rw [set1,(digits_split n).2]
  apply dispatch_cons (b := z) (l := tail) (t := 2) rfl
  rw [set3]
  have hw := write_ok 2 (low x n.bodd z) (words a n.div2.bits c tail)
  rw [set2] at hw
  have hu := write_ok 3 (high x n.bodd z) (words a n.div2.bits (low x n.bodd z :: c) tail)
  rw [set3] at hu
  rw [← (digits_split n).1] at hw hu ⊢
  exact hw.seq hu

#print axioms step_ok
end Adder
end CDHDLog.Machine.Public.Bits
