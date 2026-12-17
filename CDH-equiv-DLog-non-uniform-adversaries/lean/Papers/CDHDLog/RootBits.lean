import OddWord

/-! Synthesize the exact square-root schedule on the bit stacks. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs
open Implicit RootCode

def pairs := branch 2 (fun _ => true) fun b => (write 0 false).seq (write 0 b)

theorem pairs_ok (l a b d : Word) :
    BitEffect pairs (words a b l d)
      (words ((l.flatMap fun v => [false,v]).reverse ++ a) b [] d) (3*l.length+1) := by
  induction l generalizing a with
  | nil => exact empty rfl
  | cons v l ih =>
    rw [List.flatMap_cons,List.reverse_append,List.append_assoc,List.length_cons,
      show 3*(l.length+1)+1 = 1+(2+(3*l.length+1)) by omega]
    apply repeat_step (bit:=v) (tail:=l) rfl rfl _ (ih (v::false::a))
    rw [set2]
    have h₁ := write_ok 0 false (words a b l d)
    have h₂ := write_ok 0 v (words (false::a) b l d)
    rw [set0] at h₁ h₂
    exact h₁.seq h₂

def mirrorDepth := branch 1 (fun _ => true) fun _ => (write 0 false).seq (write 2 false)

theorem mirrorDepth_ok (k : ℕ) (a c d : Word) :
    BitEffect mirrorDepth (words a (List.replicate k false) c d)
      (words (List.replicate k false ++ a) [] (List.replicate k false ++ c) d)
      (3*k+1) := by
  induction k generalizing a c with
  | zero => exact empty rfl
  | succ k ih =>
    have he (u : Word) : List.replicate (k+1) false ++ u = List.replicate k false ++ false::u := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [he,he,List.replicate_succ,show 3*(k+1)+1 = 1+(2+(3*k+1)) by omega]
    apply repeat_step (bit:=false) (tail:=List.replicate k false) rfl rfl _ (ih _ _)
    rw [set1]
    have h₁ := write_ok 0 false (words a (List.replicate k false) c d)
    have h₂ := write_ok 2 false (words (false::a) (List.replicate k false) c d)
    rw [set0] at h₁
    rw [set2] at h₂
    exact h₁.seq h₂

def oneRow := (mirrorDepth.seq (move 2 1)).seq (write 0 true)

theorem oneRow_ok (k : ℕ) (a d : Word) :
    BitEffect oneRow (words a (List.replicate k false) [] d)
      (words (true :: (List.replicate k false ++ a)) (List.replicate k false) [] d)
      (5*k+3) := by
  have hm := mirrorDepth_ok k a [] d
  rw [List.append_nil] at hm
  have hr := reverse_into (i:=2) (j:=1) (by decide)
    (words (List.replicate k false ++ a) [] [] d) (List.replicate k false) []
  rw [pair,set2,set1,pair,set2,set1,List.reverse_replicate,List.append_nil,List.length_replicate] at hr
  have hw := write_ok 0 true (words (List.replicate k false ++ a) (List.replicate k false) [] d)
  rw [set0] at hw
  exact ((hm.seq hr).seq hw).mono (by omega)

def rows := branch 1 (fun _ => true) fun _ => oneRow

theorem rows_ok (k : ℕ) (a d : Word) :
    BitEffect rows (words a (List.replicate k false) [] d)
      (words ((corrections k).reverse ++ a) [] [] d) (3*k^2+k+1) := by
  induction k generalizing a with
  | zero => exact empty rfl
  | succ k ih =>
    rw [List.replicate_succ,corrections,List.reverse_append,List.reverse_cons,
      List.reverse_replicate,List.append_assoc,List.append_assoc,List.singleton_append,
      show 3*(k+1)^2+(k+1)+1 = 1+((5*k+3)+(3*k^2+k+1)+k) by ring]
    apply BitEffect.mono (t:=1+((5*k+3)+(3*k^2+k+1))) _ (by omega)
    apply repeat_step (bit:=false) (tail:=List.replicate k false) rfl rfl _ (ih _)
    rw [set1]
    exact oneRow_ok k a d

def rootBits := (((((splitBits.seq (move 0 2)).seq pairs).seq
  (write 0 true)).seq rows).seq (push 0 3))

theorem rootBits_ok {p : ℕ} [Fact p.Prime] (hp : 2 < p) (u : File) :
    BitEffect rootBits (atRest (p.bits::u)) (atRest ((schedule p).reverse::u))
      (32*(ell p+1)^2) := by
  let k := depth p
  let n := oddPart p/2
  have hr := reverse_into (i:=0) (j:=2) (by decide)
    (words [] (List.replicate k false) [] (encode u)) n.bits []
  rw [pair,set0,set2,pair,set0,set2,List.append_nil] at hr
  have hd := pairs_ok n.bits.reverse [] (List.replicate k false) (encode u)
  rw [List.append_nil,List.length_reverse] at hd
  have hw := write_ok 0 true (words (digits n).reverse (List.replicate k false) [] (encode u))
  rw [set0] at hw
  have hh := rows_ok k (true::(digits n).reverse) (encode u)
  have he : (schedule p).reverse = (corrections k).reverse ++ true::(digits n).reverse := by
    rw [schedule,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
  rw [← he] at hh
  have ht := (((((splitBits_ok hp u).seq hr).seq hd).seq hw).seq hh).seq (write0 _ [] [] u)
  apply ht.mono
  rw [List.length_reverse]
  have hl : k+n.bits.length+2 = ell p := split_length hp
  nlinarith [schedule_length p,Nat.pow_le_pow_left (show k ≤ ell p by omega) 2]

#print axioms rootBits_ok
end CDHDLog.Machine.Public.Bits.Regs
