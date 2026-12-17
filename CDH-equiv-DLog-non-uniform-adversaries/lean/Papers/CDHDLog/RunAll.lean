import RunNonzero

/-! Test whether the challenge is the identity using group operations.
The zero branch leaves the initially empty output word unchanged. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs Polynomial Labels
open scoped Classical

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)

theorem framed_equal (bs : Stacks) (x y : P.G) (s t : List P.G)
    {yes no : Fragment} {z : Frame P.G} {T D : ℕ}
    (h : Framed P (if x=y then yes else no) ⟨bs,x::y::s,t⟩ z T D) :
    Framed P (equal yes no) ⟨bs,x::y::s,t⟩ z (1+T) D := by
  intro l i j hs out T' D' he tail
  rw [add_assoc]
  split_ifs at h with hc
  · have hh := h l _ _ hs.tail.left out T' D' he tail
    refine .basic hs.head ?_ hh
    simp [basicStep,Basic.emit,Machine.step,Frame.atPc,Frame.extend,hc]
  · have hr := hs.tail.right
    rw [Fragment.sized] at hr
    have hh := h l _ _ hr out T' D' he tail
    refine .basic hs.head ?_ hh
    simp [basicStep,Basic.emit,Machine.step,Frame.atPc,Frame.extend,hc]

def zeroPrefix := initZero.seq (duplicate 2)
def runAll := zeroPrefix.seq (equal (pass 0) (clean.seq runNonzero))

def fullClock : Polynomial ℕ := 43+(1+(8+nonzeroClock))

theorem prefix_ok (bs : Stacks) (x : ZMod p) :
    Framed P zeroPrefix ⟨bs,[P.g,P.label x],[]⟩
      ⟨bs,[P.label x,P.label 0,P.g,P.label x],[]⟩ 43 0 :=
  Framed.of_effect fun tail =>
    (init_ok P bs (P.label x::tail) []).seq (duplicate_ok P bs (P.label x) _ _ 2 rfl)

theorem remove_prefix (bs : Stacks) (x : ZMod p) :
    Framed P clean ⟨bs,[P.label x,P.label 0,P.g,P.label x],[]⟩
      ⟨bs,[P.g,P.label x],[]⟩ 8 0 :=
  Framed.of_effect fun tail =>
    (Labels.discard_ok P bs (P.label x) (P.label 0) (P.g::P.label x::tail) []).seq
      (Labels.discard_ok P bs (P.label 0) P.g _ _)

variable (hp : 2 < p) (hP : outerCount p < p) (σ : Word) (hs : σ.length = 4*ell p)
    (J : Jacobian (quintic (parse p σ)))
include hp hP hs in
theorem runAll_ok {b : ℝ} (hg : goodCurve b _ J)
    {c : Fin (ell p) → ZMod p} (hc : coordinates J c) (x : ZMod p) :
    Exec P runAll.close x.val.bits 0 ⟨inputs p σ,[P.g,P.label x],[]⟩
      (fullClock.eval (ell p)) (queryFactor*ell p^4) := by
  let bs := inputs p σ
  have hh : ∃ z : Frame P.G, z.bits 3 = x.val.bits ∧
      Framed P (if P.label x=P.label 0 then pass 0 else clean.seq runNonzero)
        ⟨bs,[P.label x,P.label 0,P.g,P.label x],[]⟩ z
        (8+nonzeroClock.eval (ell p)) (queryFactor*ell p^4) := by
    simp only [P.label.injective.eq_iff]
    by_cases hx : x = 0
    · subst x
      rw [ite_eq_left rfl]
      have he := Framed.bit (P := P) (pass_ok bs 0) [P.label 0,P.label 0,P.g,P.label 0] []
      exact ⟨_,by rw [ZMod.val_zero]; rfl,he.mono (by omega) (Nat.zero_le _)⟩
    · rw [ite_eq_right hx]
      obtain ⟨_,he⟩ := runNonzero_ok P hp hP σ hs J hg hc x hx
      have h := (remove_prefix P bs x).seq he
      rw [zero_add] at h
      exact ⟨_,rfl,h⟩
  obtain ⟨z,hz,h⟩ := hh
  have he := ((prefix_ok P bs x).seq (framed_equal P bs _ _ _ _ h)).close
  rw [hz,zero_add] at he
  simp only [fullClock,eval_add,eval_one,eval_ofNat]
  exact he

#print axioms runAll_ok
end CDHDLog.Machine.Public.Explicit
