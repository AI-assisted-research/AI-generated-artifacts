import PublicBank
import Reframe

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Replace a bank of public field registers by the simultaneously
computed output. Iteration accommodates exponent words of arbitrary
length, including exponents larger than the field characteristic.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs
variable {n m k p C D : ℕ} [Fact p.Prime]

def frame (e : Fin n → ZMod p) := env e ++ [p.bits]

def Update (f : Fragment) (C : ℕ) (e : Fin n → ZMod p) (e' : Fin m → ZMod p) :=
  ∀ r : File, Cubic p f (frame e ++ r) (frame e' ++ r) C

variable {e : Fin n → ZMod p} {v : Fin m → ZMod p} {w : Fin k → ZMod p} {f g : Fragment}

omit [Fact p.Prime] in
theorem Update.seq (h : Update f C e v) (l : Update g D v w) : Update (f.seq g) (C+D) e w :=
  fun r => (h r).seq (l r)

omit [Fact p.Prime] in
theorem Update.mono (h : Update f C e v) (hc : C ≤ D) : Update f D e v :=
  fun r => (h r).mono hc

omit [Fact p.Prime] in
theorem env_size (e : Fin n → ZMod p) : (env e).length = n := by simp [env]

omit [Fact p.Prime] in
theorem frame_size (e : Fin n → ZMod p) : (frame e).length = n+1 := by simp [frame,env_size]

theorem env_load (e : Fin n → ZMod p) : load (env e) ≤ 11 * n * weight p := by
  simpa only [env_size] using (env_small e (tmp := []) (by intro w h; simp at h)).load_bound

theorem frame_load (e : Fin n → ZMod p) : load (frame e) ≤ 11 * (n+1) * weight p := by
  rw [frame,load_append,load,load]
  have := weight_pos p
  have := weight_length p
  nlinarith [env_load e]

def transfer (d : Fin m → Decision n) := (compute (List.ofFn d)).seq (cut m n)
def transferCost (d : Fin m → Decision n) := total (List.ofFn d) + (22*m + 11*n + 6)

theorem transfer_update (hp : 2 < p) (d : Fin m → Decision n) (e : Fin n → ZMod p) :
    Update (transfer d) (transferCost d) e (Bank.eval d e) := by
  intro r
  have hh := vector_ok hp e d r
  have hc := cut_ok (env (Bank.eval d e)) (env e) (p.bits::r)
  rw [env_size,env_size] at hc
  simp only [frame,List.append_assoc,List.singleton_append]
  apply hh.seq
  apply hc.mono
  have := weight_pos p
  nlinarith [env_load e,env_load (Bank.eval d e)]

def step (n : ℕ) (f : Fragment) := ((bury (n+1)).seq f).seq (expose (n+1))

theorem step_ok {e' : Fin n → ZMod p} (h : Update f C e e') (a : Word) (r : File) :
    BitEffect (step n f) (atRest (a::(frame e ++ r))) (atRest (a::(frame e' ++ r)))
      ((C+44*(n+1)+18)*weight p+12*a.length) := by
  have h₁ := bury_ok (frame e) a r
  have h₂ := expose_ok (frame e') a r
  rw [frame_size] at h₁ h₂
  have hm := h (a::r)
  unfold Cubic at hm
  apply ((h₁.seq hm).seq h₂).mono
  have := weight_pos p
  nlinarith [frame_load e,frame_load e']

theorem iterate {α : Type} (R : α → Fin n → ZMod p) (f : α → Bool → α)
    {A : Bool → Fragment} (ha : ∀ x b, Update (A b) C (R x) (R (f x b)))
    (bs : Word) (x : α) (r : File) :
    BitEffect (fold (fun b => step n (A b))) (atRest (bs.reverse::(frame (R x) ++ r)))
      (atRest (frame (R (bs.foldl f x)) ++ r))
      (bs.length * ((C+44*(n+1)+18)*weight p+12*bs.length+2)+3) := by
  apply fold_ok (fun z => frame (R z) ++ r) f (fun k _ => k ≤ bs.length) _ bs x le_rfl
  intro b z tail h
  exact ⟨by omega,(step_ok (ha z b) tail r).mono (by omega)⟩

#print axioms iterate
end CDHDLog.Machine.Public.Explicit
