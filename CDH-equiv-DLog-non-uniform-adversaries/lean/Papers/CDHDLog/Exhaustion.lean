import MachineCode

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. A bounded enumeration prefix. It makes no CDH queries and never
inspects advice. A failed search restores the original two group stacks.
-/
noncomputable section
namespace CDHDLog.Machine
open scoped Classical

def emit : List Bool → ℕ → Program
  | [], _ => [.halt]
  | b::bs, i => .put 3 b (i+1) :: emit bs (i+1)

/-- Compare the current power with the challenge. On a match, emit the
binary index. Otherwise add one to the exponent using the saved generator. -/
def trials : ℕ → ℕ → ℕ → Program
  | 0, _, _ => []
  | k+1, n, i =>
    let out := emit n.bits.reverse (i+1)
    let j := i+1+out.length
    .equal (i+1) j :: (out ++ (.restore (j+1) :: .copy (j+2) :: .save (j+3) ::
      .multiply (j+4) :: trials k (n+1) (j+4)))

/-- From g^(k+2) with g saved, subtract k+1 from the exponent. -/
def unwind : ℕ → ℕ → Program
  | 0, i => [.restore (i+1),.invert (i+2),.multiply (i+3)]
  | k+1, i => .restore (i+1) :: .copy (i+2) :: .save (i+3) ::
      .invert (i+4) :: .multiply (i+5) :: unwind k (i+5)

def enumeration (k : ℕ) : Program :=
  let check := trials (k+2) 0 5
  .copy 1 :: .save 2 :: .copy 3 :: .invert 4 :: .multiply 5 ::
    (check ++ unwind k (5+check.length))

variable {p : ℕ} (P : Presentation p)
local instance : Group P.G := P.group

def initial (a : ZMod p) (σ : List Bool) : State P.G :=
  {bits := inputs p σ, main := [P.g,P.label a]}

private def testState (a : ZMod p) (σ : List Bool) (n i : ℕ) : State P.G :=
  {pc := i, bits := inputs p σ, main := [P.g^n,P.label a], aux := [P.g]}

private theorem init_run (a : ZMod p) (σ : List Bool) {k : ℕ} {code : Program}
    (h : At code 0 (enumeration k)) :
    run P .forward code (initial P a σ) 5 = some (testState P a σ 0 5) := by
  unfold enumeration at h
  simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
    initial,testState,Bind.bind,Option.bind,pure,h.head,h.tail.head,h.tail.tail.head,
    h.tail.tail.tail.head,h.tail.tail.tail.tail.head,inv_mul_cancel,pow_zero]

private theorem emit_run (bits : List Bool) (s : State P.G) {code : Program}
    (h : At code s.pc (emit bits s.pc)) :
    ∃ t ≤ (emit bits s.pc).length, ∃ u,
      run P .forward code s t = some u ∧ code[u.pc]? = some .halt ∧
        u.queries = s.queries ∧ u.bits 3 = bits.reverse ++ s.bits 3 := by
  induction bits generalizing s with
  | nil => exact ⟨0,Nat.zero_le _,s,rfl,h.head,rfl,rfl⟩
  | cons b bs ih =>
    rw [emit] at h
    let s' := {s with pc := s.pc+1, bits := Function.update s.bits 3 (b :: s.bits 3)}
    have hr : run P .forward code s 1 = some s' := by
      change step P .forward code s = _
      unfold step; rw [h.head]; rfl
    obtain ⟨t,ht,u,he,hu,hq,hb⟩ := ih s' h.tail
    refine ⟨1+t,?_,u,seq_run P hr he,hu,hq,?_⟩
    · rw [emit,List.length_cons,add_comm]
      exact Nat.add_le_add_right ht _
    · simpa [s'] using hb

private theorem next_trial {code : Program} (a : ZMod p) (σ : List Bool) (n i : ℕ)
    {rest : Program} (h : At code i (.restore (i+1) :: .copy (i+2) :: .save (i+3) ::
      .multiply (i+4) :: rest)) :
    run P .forward code (testState P a σ n i) 4 = some (testState P a σ (n+1) (i+4)) := by
  simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
    testState,Bind.bind,Option.bind,pure,h.head,h.tail.head,h.tail.tail.head,
    h.tail.tail.tail.head,pow_succ']

private theorem unwind_run (a : ZMod p) (σ : List Bool) {k i : ℕ} {code : Program}
    (h : At code i (unwind k i)) :
    run P .forward code (testState P a σ (k+2) i) (unwind k i).length =
      some (moved (i+(unwind k i).length) (initial P a σ)) := by
  induction k generalizing i with
  | zero =>
    rw [unwind] at h ⊢
    simp only [run,List.length_cons,List.length_nil,Function.iterate_succ_apply,
      Function.iterate_zero_apply,step,initial,testState,moved,Bind.bind,Option.bind,pure,
      h.head,h.tail.head,h.tail.tail.head,pow_succ',pow_zero,mul_one,inv_mul_cancel_left,Nat.add_zero]
  | succ k ih =>
    rw [unwind] at h ⊢
    have hr : run P .forward code (testState P a σ (k+1+2) i) 5 =
        some (testState P a σ (k+2) (i+5)) := by
      simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
        testState,Bind.bind,Option.bind,pure,h.head,h.tail.head,h.tail.tail.head,
        h.tail.tail.tail.head,h.tail.tail.tail.tail.head,pow_succ',inv_mul_cancel_left]
    have h' := seq_run P hr (ih h.tail.tail.tail.tail.tail)
    simp only [List.length_cons]
    rw [show (unwind k (i+5)).length+1+1+1+1+1 = 5+(unwind k (i+5)).length by omega,
        ← add_assoc]
    exact h'

def found (code : Program) (s : State P.G) (a : ZMod p) (budget : ℕ) :=
  ∃ t ≤ budget, ∃ u, run P .forward code s t = some u ∧
    code[u.pc]? = some .halt ∧ u.queries = 0 ∧ u.bits 3 = a.val.bits

private theorem found_pre {code : Program} {s v : State P.G} {i j k : ℕ} {a : ZMod p}
    (h : run P .forward code s i = some v) (hf : found P code v a j) (hij : i+j ≤ k) :
    found P code s a k := by
  obtain ⟨t,ht,u,he,hu,hq,hb⟩ := hf
  exact ⟨i+t,by omega,u,seq_run P h he,hu,hq,hb⟩

private theorem trials_run [Fact p.Prime] (a : ZMod p) (σ : List Bool) {code : Program}
    (k n i : ℕ) (hn : n ≤ a.val) (h : At code i (trials k n i)) :
    found P code (testState P a σ n i) a (trials k n i).length ∨
    (n+k ≤ a.val ∧ ∃ t ≤ (trials k n i).length,
      run P .forward code (testState P a σ n i) t =
        some (testState P a σ (n+k) (i+(trials k n i).length))) := by
  induction k generalizing n i with
  | zero => exact Or.inr ⟨hn,0,le_rfl,rfl⟩
  | succ k ih =>
    let out := emit n.bits.reverse (i+1)
    let j := i+1+out.length
    rw [trials] at h
    have hc : code[i]? = some (.equal (i+1) j) := h.head
    have hl : (trials (k+1) n i).length = 1+out.length+4+(trials k (n+1) (j+4)).length := by
      simp only [trials,List.length_cons,List.length_append]
      unfold j out
      omega
    rw [hl]
    by_cases hn' : n = a.val
    · have he : P.g^n = P.label a := by rw [hn', P.power]
      have hr : run P .forward code (testState P a σ n i) 1 =
          some (testState P a σ n (i+1)) := by
        simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
          testState,Bind.bind,Option.bind,pure,hc,he,↓reduceIte]
      left
      apply found_pre P hr (j := out.length) _ (by omega)
      obtain ⟨t,ht,u,hu,hh,hq,hb⟩ :=
        emit_run P n.bits.reverse (testState P a σ n (i+1)) h.tail.left
      refine ⟨t,ht,u,hu,hh,hq,?_⟩
      rw [hb,List.reverse_reverse]
      change n.bits ++ [] = _
      rw [List.append_nil,hn']
    have hne : P.g^n ≠ P.label a := by
      intro he
      have hlt : n < p := hn.trans_lt (ZMod.val_lt a)
      have ee : P.label (n : ZMod p) = P.label a := by
        rw [P.power,ZMod.val_natCast_of_lt hlt,he]
      exact hn' ((ZMod.val_natCast_of_lt hlt).symm.trans (congrArg ZMod.val (P.label.injective ee)))
    have hr : run P .forward code (testState P a σ n i) 1 =
        some (testState P a σ n j) := by
      simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
        testState,Bind.bind,Option.bind,pure,hc,hne,↓reduceIte]
    have hs := seq_run P hr (next_trial P a σ n j h.tail.right)
    rcases ih (n+1) (j+4) (by omega) h.tail.right.tail.tail.tail.tail with
      hf | ⟨hbound,t,ht,he⟩
    · exact Or.inl (found_pre P hs hf (by omega))
    · right
      refine ⟨by omega,1+4+t,by omega,?_⟩
      rw [show n+(k+1) = n+1+k by omega,
        show i+(1+out.length+4+(trials k (n+1) (j+4)).length) =
          j+4+(trials k (n+1) (j+4)).length by unfold j; omega]
      exact seq_run P hs he

/-- On every prime order and every advice, a prefix either solves the
problem immediately or establishes that p exceeds the cutoff and restores
all inputs for the suffix. Each path takes at most the prefix length. -/
theorem enumeration_run [Fact p.Prime] (a : ZMod p) (σ : List Bool) (k : ℕ)
    {code : Program} (h : At code 0 (enumeration k)) :
    found P code (initial P a σ) a (enumeration k).length ∨
    (k+2 < p ∧ ∃ t ≤ (enumeration k).length,
      run P .forward code (initial P a σ) t =
        some (moved (enumeration k).length (initial P a σ))) := by
  have hr := init_run P a σ h
  let check := trials (k+2) 0 5
  let back := unwind k (5+check.length)
  have hl : (enumeration k).length = 5+check.length+back.length := by
    simp only [enumeration, List.length_cons,List.length_append]
    unfold back check
    omega
  unfold enumeration at h
  have h' : At code 5 (check ++ back) := h.tail.tail.tail.tail.tail
  rw [hl]
  rcases trials_run P a σ (k+2) 0 5 (Nat.zero_le _) h'.left with hf | ⟨hbound,t,ht,he⟩
  · exact Or.inl (found_pre P hr hf (by unfold check back; omega))
  · have hb := unwind_run P a σ h'.right
    rw [zero_add] at he hbound
    refine Or.inr ⟨hbound.trans_lt (ZMod.val_lt a),5+t+back.length,?_,?_⟩
    · change t ≤ check.length at ht
      omega
    · exact seq_run P (seq_run P hr he) hb

#print axioms enumeration_run
end CDHDLog.Machine
