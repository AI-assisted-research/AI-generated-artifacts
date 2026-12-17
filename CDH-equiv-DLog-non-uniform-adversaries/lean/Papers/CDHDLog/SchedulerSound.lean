import Traces

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Every terminating source trace is realized by the assembled program
within its declared transition and query bounds.
-/

noncomputable section
namespace CDHDLog.Machine.Public
open scoped Classical
variable {p : ℕ} {P : Presentation p} {s : Schedule} {out : List Bool}
    {i : ℕ} {f : Frame P.G} {t d : ℕ}

def Runs (P : Presentation p) (s : Schedule) (out : List Bool) (start : State P.G)
    (t d : ℕ) :=
  ∃ (z : State P.G), run P .forward (assemble s) start t = some z ∧
    (assemble s)[z.pc]? = some .halt ∧ z.queries ≤ start.queries + d ∧ z.bits 3 = out

theorem Runs.weaken {x : State P.G} {u v : ℕ} (h : Runs P s out x t d)
    (ht : t ≤ u) (hd : d ≤ v) : Runs P s out x u v := by
  obtain ⟨z,hr,hh,hq,ho⟩ := h
  exact ⟨z,pad P hr hh ht,hh,by omega,ho⟩

theorem Runs.before {x y : State P.G} {u v : ℕ}
    (h : Runs P s out y t d) (hr : run P .forward (assemble s) x u = some y)
    (hv : y.queries ≤ x.queries + v) : Runs P s out x (u+t) (v+d) := by
  obtain ⟨z,hz,hh,hq,ho⟩ := h
  exact ⟨z,seq_run P hr hz,hh,by omega,ho⟩

variable [Fact p.Prime]

theorem Exec.sound (h : Exec P s out i f t d) (q : ℕ) :
    Runs P s out (f.atPc (address s i) q) t d := by
  induction h generalizing q with
  | halt h ho =>
    exact ⟨_,rfl,(position h).head,le_rfl,ho⟩
  | weaken _ ht hd ih => exact (ih q).weaken ht hd
  | basic h hb _ ih =>
    simpa only [zero_add] using
      Runs.before (v := 0) (ih q) (basic_step P h hb q) le_rfl
  | @horner i j a x r bits xs ys t d h _ ih =>
    have hr := horner_run P a x r bits xs ys (position h) q
    exact (ih (q+5)).before hr le_rfl
  | @trial i tape yes no a x r bits xs ys t d β J hg h _ ih =>
    obtain ⟨u,ht,v,hd,hr⟩ := trial_run P a x r bits xs ys J hg tape (position h) q
    rw [← apply_ite (address s)] at hr
    exact ((ih (q+v)).before (v := v) hr le_rfl).weaken
      (Nat.add_le_add_right ht t) (Nat.add_le_add_right hd d)
  | @root i j ξ v xs ys bits t d h hp hξ hv hs _ ih =>
    obtain ⟨e,he,hv',xs',u,ht,w,hd,hr⟩ :=
      RootCode.root_machine P hp ξ v hξ hv hs (position h) xs ys bits q
    exact ((ih e he hv' xs' (q+w)).before (v := w) hr le_rfl).weaken
      (Nat.add_le_add_right ht t) (Nat.add_le_add_right hd d)
  | @project i j a x xs ys bits t d k J h hp _ ih =>
    obtain ⟨xs',u,ht,w,hd,hr⟩ :=
      CantorCode.projection_machine a J x P hp k (position h) xs ys bits q
    exact ((ih xs' (q+w)).before (v := w) hr le_rfl).weaken
      (Nat.add_le_add_right ht t) (Nat.add_le_add_right hd d)

#print axioms Exec.sound
end CDHDLog.Machine.Public
