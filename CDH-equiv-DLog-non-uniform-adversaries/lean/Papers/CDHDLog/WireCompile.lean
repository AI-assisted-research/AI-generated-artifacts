import WireStart

/-! A single network for every description at a fixed level.
A halting run may be shorter than the common unrolling time. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open Machine
open scoped Classical

def cost (c p k w t : ℕ) :=
  ports p (w+1+2*t) w * Request.orderCost k w + loopCost c p (w+1) w t + w

def Result (L : Level) (dir : Direction) (d : L.D) (s : State (Label L d)) (out : Bits) : Prop :=
  match dir with
  | .forward => out = word L.width (decode (s.bits 3))
  | .reverse => ∀ z, s.main.head? = some (Multiplicative.ofAdd z) → L.repr d z out

variable {L : Level} {dir : Direction} {op : Ops} {d : L.D} {code : Program}

theorem correct_output {s : Frame} {t : State (Label L d)} (h : Matches L d s t) :
    Result L dir d t (answer L.width dir s) := by
  cases dir with
  | forward =>
    simp only [Result,answer,h.bits]
    exact output_word _ _
  | reverse =>
    intro z hz
    have hm := h.main
    cases he : t.main with
    | nil => simp [he] at hz
    | cons x xs =>
      simp only [he,List.head?_cons,Option.some.injEq] at hz
      rw [he,Stack,hz] at hm
      simp only [answer,exact_label hm.1]
      exact hm.1

theorem pad {p : ℕ} (P : Presentation p) {s u : State P.G} {i t : ℕ}
    (hi : i ≤ t) (h : run P dir code s i = some u) (hh : code[u.pc]? = some .halt) :
    run P dir code s t = some u := by
  induction t,hi using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    unfold run at *
    rw [Function.iterate_succ_apply',ih]
    simp [Machine.step,hh]

def Compiled (L : Level) (dir : Direction) (code : Program)
    (σ : ℕ → Bits) (t : ℕ) (N : Net) : Prop :=
  ∀ r : Request L dir, ∀ i ≤ t, ∀ s,
    run (semantic (L.p r.d) (L.prime r.d)) dir code (r.initial σ) i = some s →
    code[s.pc]? = some .halt → Result L dir r.d s (N.eval r.q r.raw)

theorem compile_one (ho : Correct L op) (dir : Direction) (code : Program)
    (σ : ℕ → Bits) (t : ℕ) :
    ∃ N : Net, N.cost ≤ cost op.cost code.length (Finset.univ.image L.p).card L.width t ∧
      Compiled L dir code σ t N := by
  obtain ⟨B,hB,e⟩ := (Request.start_cost (L:=L) (dir:=dir)
    (P:=code.length) (D:=L.width+1+2*t) σ).layer
  obtain ⟨C,hC,e'⟩ := unroll (code:=code) (dir:=dir) (O:=@Request.q L dir)
    ho (Request.parts.1.weaken hB.le) Request.descLen t e
  obtain ⟨N,hN,he⟩ := extract (hB.trans hC) (output_ready (dir:=dir) e') (fun _ => answer_length ..)
  refine ⟨N,hN,?_⟩
  intro r i hi s hr hh
  have hs := simulate ho r.valid (Request.start_ok σ r) t (pad _ hi hr hh)
  have he' := he r
  change N.eval r.q r.raw = _ at he'
  rw [he']
  exact correct_output hs

#print axioms compile_one
end CDHDLog.Circuits.Compiler
