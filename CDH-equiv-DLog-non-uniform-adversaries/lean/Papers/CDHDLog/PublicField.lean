import ModularPower

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Public field arithmetic at arbitrary fixed stack depth. A polynomial
budget counts all public transitions. The instructions issue no queries.
-/
noncomputable section
namespace CDHDLog.Machine.Public
open Bits Bits.Regs

def weight (p : ℕ) := (p.bits.length+1)^3

def Cubic (p : ℕ) (f : Fragment) (x y : File) (C : ℕ) :=
  BitEffect f (atRest x) (atRest y) (C * weight p)

variable {p n k C D : ℕ} {a b : Fragment} {x y z : File}

theorem Cubic.seq (h : Cubic p a x y C) (g : Cubic p b y z D) :
    Cubic p (a.seq b) x z (C+D) := by
  unfold Cubic at *
  rw [add_mul]
  exact h.seq g

theorem Cubic.mono (h : Cubic p a x y C) (hc : C ≤ D) : Cubic p a x y D :=
  BitEffect.mono h (Nat.mul_le_mul_right _ hc)

theorem weight_pos (p : ℕ) : 1 ≤ weight p := by change 0 < (p.bits.length+1)^3; positivity

theorem weight_length (p : ℕ) : p.bits.length ≤ weight p := by
  have hh := Nat.pow_le_pow_right (n := p.bits.length+1) (by omega) (by decide : 1 ≤ 3)
  rw [pow_one] at hh
  exact (Nat.le_succ _).trans hh

theorem weight_sq (p : ℕ) : (p.bits.length+1)^2 ≤ weight p := by
  unfold weight
  exact Nat.pow_le_pow_right (by omega) (by decide)

namespace Explicit

def file (p : ℕ) (u r : File) := u ++ p.bits :: r
def Small (p : ℕ) (u : File) := ∀ w ∈ u, w.length ≤ p.bits.length

variable {u v r : File}

theorem Small.cons (h : Small p u) {w : Word} (hw : w.length ≤ p.bits.length) :
    Small p (w::u) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hw
  · exact h t ht

theorem Small.take (h : Small p u) (k : ℕ) : Small p (u.take k) :=
  fun w hw => h w (List.mem_of_mem_take hw)

theorem Small.load_bound (h : Small p u) :
    load u ≤ 11 * u.length * weight p := by
  induction u with
  | nil => simp [load]
  | cons w u ih =>
    have hw := (h w (List.mem_cons_self ..)).trans (weight_length p)
    have hu := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [load,List.length_cons]
    have := weight_pos p
    nlinarith

theorem small_pick (h : Small p u) (k : ℕ) (hk : k < u.length) (r : File) :
    Cubic p (pick k) (file p u r) (u[k] :: file p u r) (22*k+24) := by
  have he : file p u r = u.take k ++ (u[k] :: file p (u.drop (k+1)) r) := by
    conv => lhs; unfold file; lhs; rw [← List.take_append_drop k u]
    rw [List.drop_eq_getElem_cons hk,List.append_assoc,List.cons_append]
    rfl
  have ht := (h.take k).load_bound
  rw [List.length_take,min_eq_left hk.le] at ht
  have hw := (h _ (List.getElem_mem hk)).trans (weight_length p)
  rw [he]
  have hh := pick_ok (u.take k) u[k] (file p (u.drop (k+1)) r)
  rw [List.length_take,min_eq_left hk.le] at hh
  apply hh.mono
  have := weight_pos p
  nlinarith

variable [Fact p.Prime]

def word (x : ZMod p) := x.val.bits

theorem word_bound (x : ZMod p) : (word x).length ≤ p.bits.length := bits_mono x.val_lt.le

theorem one_ok (u r : File) :
    Cubic p unitWord (file p u r) (word (1 : ZMod p) :: file p u r) 6 := by
  rw [word,ZMod.val_one]
  exact (unit_word [] _).mono (Nat.le_mul_of_pos_right _ (weight_pos p))

def sum (k : ℕ) := Regs.add.seq (modulo k)
def product (k : ℕ) := multiply.seq (modulo k)

theorem sum_ok (h : Small p u) (a b : ZMod p) (r : File) :
    Cubic p (sum u.length) (word a :: word b :: file p u r)
      (word (a+b) :: file p u r) (22*u.length + 3800) := by
  have ha := word_bound a
  have hb := word_bound b
  have he := (Regs.add_ok a.val b.val (file p u r)).seq
    (modulo_ok (a.val+b.val) p (Fact.out : p.Prime).pos u r)
  have ht : ((a.val+b.val).bits.length+p.bits.length+1)^2 ≤ 9 * weight p := by
    have := Adder.add_length a.val b.val
    unfold word at ha hb
    have hg := Nat.pow_le_pow_left (show (a.val+b.val).bits.length+p.bits.length+1 ≤
      3*(p.bits.length+1) by omega) 2
    nlinarith [weight_sq p]
  unfold word at *
  rw [ZMod.val_add]
  apply he.mono
  have := weight_length p
  have := weight_pos p
  nlinarith [h.load_bound]

theorem product_ok (h : Small p u) (a b : ZMod p) (r : File) :
    Cubic p (product u.length) (word a :: word b :: file p u r)
      (word (a*b) :: file p u r) (22*u.length + 9000) := by
  have ha := word_bound a
  have hb := word_bound b
  unfold word at ha hb
  have he := (multiply_ok a.val b.val (file p u r)).seq
    (modulo_ok (a.val*b.val) p (Fact.out : p.Prime).pos u r)
  have ht : ((a.val*b.val).bits.length+p.bits.length+1)^2 ≤ 9 * weight p := by
    have := mul_length a.val b.val
    have hg := Nat.pow_le_pow_left (show (a.val*b.val).bits.length+p.bits.length+1 ≤
      3*(p.bits.length+1) by omega) 2
    nlinarith [weight_sq p]
  have hu : (a.val.bits.length+b.val.bits.length+1)^2 ≤ 4 * weight p := by
    have hg := Nat.pow_le_pow_left (show a.val.bits.length+b.val.bits.length+1 ≤
      2*(p.bits.length+1) by omega) 2
    nlinarith [weight_sq p]
  unfold word
  rw [ZMod.val_mul]
  apply he.mono
  nlinarith [h.load_bound]

#print axioms product_ok
end Explicit
end CDHDLog.Machine.Public
