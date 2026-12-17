import PublicExpr

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Public compilation of finite decision trees, including all equality
branches used by the Cantor code. No oracle instruction occurs.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs
variable {n p : ℕ} [Fact p.Prime]

def control : Decision n → Fragment
  | .leaf x => expr x 0
  | .test x y a b => ((expr y 0).seq (expr x 1)).seq (conditional (control a) (control b))

def budget : Decision n → ℕ
  | .leaf x => cost x 0
  | .test x y a b => cost y 0 + cost x 1 + (48 + max (budget a) (budget b))

theorem conditional_cubic {f g : Fragment} {x y : File} {A B : ℕ} (a b : ZMod p)
    (h : a = b → Cubic p f x y A) (k : a ≠ b → Cubic p g x y B) :
    Cubic p (conditional f g) (word a :: word b :: x) y (48 + max A B) := by
  have hr : Cubic p (if a.val=b.val then f else g) x y (max A B) := by
    split
    · rename_i he
      exact (h (ZMod.val_injective p he)).mono (le_max_left _ _)
    · rename_i he
      exact (k (fun hm => he (congrArg ZMod.val hm))).mono (le_max_right _ _)
  have he := conditional_ok (yes := f) (no := g) a.val b.val x hr
  apply he.mono
  rw [add_mul]
  have ha := (word_bound a).trans (weight_length p)
  have hb := (word_bound b).trans (weight_length p)
  unfold word at ha hb
  have := weight_pos p
  omega

theorem decision (hp : 2 < p) (e : Fin n → ZMod p) (d : Decision n) (r : File) :
    Cubic p (control d) (file p (env e) r)
      (word (d.eval e) :: file p (env e) r) (budget d) := by
  have hnil : Small p [] := by intro w hw; simp at hw
  induction d with
  | leaf x => exact expression hp e x [] r hnil
  | test x y a b ih jh =>
    have hy := expression hp e y [] r hnil
    have hx := expression hp e x _ r (hnil.cons (word_bound (y.eval e)))
    rw [file_env_cons,List.length_cons] at hx
    simp only [control,budget,Decision.eval]
    apply (hy.seq hx).seq
    apply conditional_cubic
    · intro he
      rwa [ite_eq_left he]
    · intro he
      rwa [ite_eq_right he]

theorem public_wire (k : Fin 5) :
    ∃ (f : Fragment) (C : ℕ), ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ∀ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (x y : Reduced (quintic a)) (r : File),
      let := J.law
      let src := file p (env (CantorCode.pack a x y)) r
      Cubic p f src (word (CantorCode.wire (x+y) k) :: src) C := by
  obtain ⟨d,hd⟩ := CantorCode.wire_program k
  refine ⟨control d,budget d,?_⟩
  intro p inst hp a J x y r
  dsimp only
  rw [← hd p a J x y]
  exact decision hp _ _ _

#print axioms decision
#print axioms public_wire
end CDHDLog.Machine.Public.Explicit
