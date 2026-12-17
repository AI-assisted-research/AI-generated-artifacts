import Scheduler

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Certified traces in the public scheduling language. Every hidden
instruction has an explicit data interface. A continuation must accept
all possible unused register tails.
-/

noncomputable section
namespace CDHDLog.Machine.Public
open scoped Classical

structure Frame (G : Type) where
  bits : Tape → List Bool
  main : List G
  aux : List G := []

def Frame.atPc {G : Type} (f : Frame G) (i q : ℕ) : State G :=
  {pc := i,bits := f.bits,main := f.main,aux := f.aux,queries := q}

variable {p : ℕ} (P : Presentation p)

def basicStep (b : Basic) (f : Frame P.G) := step P .forward [b.emit id] (f.atPc 0 0)

def bank {n : ℕ} (e : Fin n → ZMod p) (xs ys : List P.G)
    (bits : Tape → List Bool) (bs : List Bool) : Frame P.G :=
  ⟨Bank.registers p bits bs,FieldExpr.envStack P e [] xs,ys⟩

theorem basic_step {s : Schedule} {i j : ℕ} {b : Basic} {f g : Frame P.G}
    (h : s[i]? = some (.basic b)) (hb : basicStep P b f = some (g.atPc j 0)) (q : ℕ) :
    run P .forward (assemble s) (f.atPc (address s i) q) 1 =
      some (g.atPc (address s j) q) := by
  let translate := fun u : State P.G => {u with pc := address s u.pc,queries := q}
  suffices run P .forward (assemble s) (f.atPc (address s i) q) 1 =
      (basicStep P b f).map translate by rw [this,hb]; rfl
  have hh : (assemble s)[address s i]? = some (b.emit (address s)) := (position h).head
  simp only [run,Function.iterate_one,basicStep,Frame.atPc,step,hh,
    List.getElem?_cons_zero,Bind.bind,Option.bind,pure]
  cases b <;> simp only [Basic.emit,id_eq,Option.map_some,translate]
  all_goals split <;> try rfl
  all_goals split <;> try rfl

variable [Fact p.Prime]

/-- The last two indices bound time and CDH calls separately. The source
language contains neither a general CDH nor a discrete-log instruction. -/
inductive Exec (s : Schedule) (out : List Bool) : ℕ → Frame P.G → ℕ → ℕ → Prop where
  | halt {i f} : s[i]? = some .halt → f.bits 3 = out → Exec s out i f 0 0
  | weaken {i f t d t' d'} : Exec s out i f t d → t ≤ t' → d ≤ d' → Exec s out i f t' d'
  | basic {i j b f g t d} : s[i]? = some (.basic b) → basicStep P b f = some (g.atPc j 0) →
      Exec s out j g t d → Exec s out i f (1+t) d
  | horner {i j a x r bits xs ys t d} : s[i]? = some (.horner j) →
      Exec s out j ⟨bits,P.label ((quintic a).eval (r*x)) :: xs,ys⟩ t d →
      Exec s out i ⟨bits,P.label x :: xs,coeffs P a r ys⟩ (18+t) (5+d)
  | trial {i tape yes no a x r bits xs ys t d β} (J : Jacobian (quintic a)) :
      goodCurve β _ J → s[i]? = some (.trial tape yes no) →
      Exec s out (if IsSquare ((quintic a).eval (r*x)) then yes else no)
        ⟨Function.update bits tape [],P.g :: P.label (((quintic a).eval (r*x))^(p/2)) :: xs,ys⟩ t d →
      Exec s out i ⟨Function.update bits tape (p/2).bits.reverse,
        P.label x :: P.g :: xs,coeffs P a r (P.g::ys)⟩ (7*ell p+27+t) (2*ell p+5+d)
  | root {i j ξ v xs ys bits t d} : s[i]? = some (.root j) →
      2 < p → ¬ IsSquare ξ → v ≠ 0 → IsSquare v →
      (∀ (e : Fin 5 → ZMod p), e 3 ^ 2 = v →
        P.label (e 3) = (Implicit.sqrtLabel P ξ (P.label v)).1 →
        ∀ xs', Exec s out j (bank P e xs' ys bits []) t d) →
      Exec s out i (bank P (RootCode.slots (RootCode.init ξ v)) xs ys bits
        (RootCode.schedule p)) (RootCode.steps p+t) (RootCode.calls p+d)
  | project {i j a x xs ys bits t d} {k : ℕ} (J : Jacobian (quintic a)) :
      s[i]? = some (.project j) → 2 < p →
      (∀ xs', Exec s out j (bank P (CantorCode.pack a x (let := J.law; k • x)) xs' ys bits []) t d) →
      Exec s out i (bank P (CantorCode.pack a x (let := J.law; 0)) xs ys bits k.bits.reverse)
        (k.bits.length * (CantorCode.digitBound*ell p+2)+1+t)
        (k.bits.length * (CantorCode.digitBound*ell p)+d)

#print axioms basic_step
end CDHDLog.Machine.Public
