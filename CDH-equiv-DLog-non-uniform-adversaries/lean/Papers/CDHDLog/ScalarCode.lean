import ControlCode

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. Closure of the machine's finite decision language under scalar
operations and case splits, uniformly over odd prime fields.
-/
noncomputable section
namespace CDHDLog.Machine
open FieldExpr
variable {n : ℕ}

/-- An instance of an n-input computation. Uniformity of the code means
the same syntax applies to every such instance, even at different orders. -/
structure Input (n : ℕ) where
  p : ℕ
  [prime : Fact p.Prime]
  val : Fin n → ZMod p

attribute [instance] Input.prime
abbrev Scalar (n : ℕ) := (s : Input n) → ZMod s.p

namespace Decision

def bind : Decision n → (FieldExpr n → Decision n) → Decision n
  | .leaf x, f => f x
  | .test x y a b, f => .test x y (a.bind f) (b.bind f)

theorem bind_eval (s : Input n) (d : Decision n) (f : FieldExpr n → Decision n)
    (F : ZMod s.p → ZMod s.p) (h : ∀ x, (f x).eval s.val = F (x.eval s.val)) :
    (d.bind f).eval s.val = F (d.eval s.val) := by
  induction d with
  | leaf x => exact h x
  | test x y a b ih jh =>
    simp only [bind,eval,ih,jh]
    split <;> rfl

end Decision

/-- A *single* finite field program evaluates the indicated scalar. -/
def ScalarCode (F : Scalar n) : Prop :=
  ∃ d : Decision n, ∀ s : Input n, d.eval s.val = F s

namespace ScalarCode
variable {F G X Y : Scalar n}

theorem congr (h : ScalarCode F) (e : ∀ s, F s = G s) : ScalarCode G := funext e ▸ h

theorem var (i : Fin n) : ScalarCode (fun s : Input n => s.val i) :=
  ⟨.leaf (.var i),fun _ => rfl⟩

theorem one : ScalarCode (fun s : Input n => (1 : ZMod s.p)) :=
  ⟨.leaf .one,fun _ => rfl⟩

theorem neg (h : ScalarCode F) : ScalarCode (fun s => - F s) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d.bind (fun x => .leaf (.neg x)), fun s => ?_⟩
  dsimp only
  rw [← hd]
  exact Decision.bind_eval s _ _ (fun x => -x) (fun _ => rfl)

theorem inv (h : ScalarCode F) : ScalarCode (fun s => (F s)⁻¹) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d.bind (fun x => .leaf (.inv x)), fun s => ?_⟩
  dsimp only
  rw [← hd]
  exact Decision.bind_eval s _ _ (fun x => x⁻¹) (fun _ => rfl)

theorem add (h : ScalarCode F) (k : ScalarCode G) : ScalarCode (fun s => F s + G s) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  refine ⟨d.bind (fun x => e.bind fun y => .leaf (.add x y)),fun s => ?_⟩
  dsimp only
  rw [← hd,← he]
  exact Decision.bind_eval s _ _ (fun x => x + e.eval s.val)
    (fun x => Decision.bind_eval s _ _ (fun y => x.eval s.val + y) (fun _ => rfl))

theorem mul (h : ScalarCode F) (k : ScalarCode G) : ScalarCode (fun s => F s * G s) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  refine ⟨d.bind (fun x => e.bind fun y => .leaf (.mul x y)),fun s => ?_⟩
  dsimp only
  rw [← hd,← he]
  exact Decision.bind_eval s _ _ (fun x => x * e.eval s.val)
    (fun x => Decision.bind_eval s _ _ (fun y => x.eval s.val * y) (fun _ => rfl))

theorem sub (h : ScalarCode F) (k : ScalarCode G) : ScalarCode (fun s => F s - G s) :=
  (h.add k.neg).congr (by intro s; rw [sub_eq_add_neg])

theorem div (h : ScalarCode F) (k : ScalarCode G) : ScalarCode (fun s => F s / G s) :=
  (h.mul k.inv).congr (by intro s; rw [div_eq_mul_inv])

theorem zero : ScalarCode (fun s : Input n => (0 : ZMod s.p)) :=
  (one.sub one).congr (by intro s; simp)

theorem sum {ι : Type} (I : Finset ι) (V : ι → Scalar n)
    (h : ∀ i ∈ I, ScalarCode (V i)) : ScalarCode (fun s => ∑ i ∈ I, V i s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | @insert a I hn ih =>
    refine ((h a (Finset.mem_insert_self _ _)).add (ih (fun i hi =>
      h i (Finset.mem_insert_of_mem hi)))).congr ?_
    intro s
    rw [Finset.sum_insert hn]

theorem branch (h : ScalarCode F) (k : ScalarCode G)
    (hx : ScalarCode X) (hy : ScalarCode Y) :
    ScalarCode (fun s => if F s = G s then X s else Y s) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨d.bind (fun x => e.bind fun y => .test x y a b),fun s => ?_⟩
  dsimp only
  rw [← hd,← he,← ha,← hb]
  exact Decision.bind_eval s _ _
    (fun x => if x = e.eval s.val then a.eval s.val else b.eval s.val)
    (fun x => Decision.bind_eval s _ _
      (fun y => if x.eval s.val = y then a.eval s.val else b.eval s.val) (fun _ => rfl))
end ScalarCode
end CDHDLog.Machine
