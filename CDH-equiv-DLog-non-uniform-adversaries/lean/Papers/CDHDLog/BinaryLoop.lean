import VectorCode

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. A binary loop with two compiled bodies. The start and stop addresses
are arbitrary, and the step budget is separate from the query budget.
-/

noncomputable section
namespace CDHDLog.Machine.Bank
open FieldExpr
variable {n m k p : ℕ} [Fact p.Prime] (P : Presentation p)

/-- A new register frame is pushed. Unused labels below that frame are
irrelevant to the continuation. -/
def Update (A : Block) (C : ℕ) (e : Fin n → ZMod p) (e' : Fin m → ZMod p) :=
  ∀ tail aux : List P.G, ∃ tail' : List P.G,
    Bounded P A (envStack P e [] tail) aux (envStack P e' [] tail') aux (C*ell p) (C*ell p)

variable {P} {a b : Block} {C D : ℕ} {e : Fin n → ZMod p} {v : Fin m → ZMod p}
    {w : Fin k → ZMod p}

omit [Fact p.Prime] in
theorem Update.seq (h : Update P a C e v) (g : Update P b D v w) :
    Update P (a.thenDo b) (C+D) e w := by
  intro t u
  obtain ⟨t',ht⟩ := h t u
  obtain ⟨t'',ht'⟩ := g t' u
  rw [add_mul]
  exact ⟨t'',ht.seq ht'⟩

omit [Fact p.Prime] in
theorem Update.mono (h : Update P a C e v) (hcd : C ≤ D) : Update P a D e v := by
  intro t u
  obtain ⟨t',ht⟩ := h t u
  exact ⟨t',weaken ht (Nat.mul_le_mul_right _ hcd) (Nat.mul_le_mul_right _ hcd)⟩

theorem transfer_update (hp : 2 < p) (A : Fin m → Decision n) :
    Update P (transfer A) (bound (emit A)) e (eval A e) :=
  fun tail aux => ⟨_, transfer_correct P hp e tail aux A⟩

def addr (A : Bool → Block) (i : ℕ) (b : Bool) :=
  if b then i+1+((A false) (i+1)).length+1 else i+1

def branch (A : Bool → Block) (i : ℕ) (b : Bool) :=
  A b (addr A i b) ++ [.read 3 i i i]

def loop (A : Bool → Block) (stop : ℕ) : Block :=
  fun i => .read 0 stop (addr A i false) (addr A i true) ::
    (branch A i false ++ branch A i true)

private theorem located {A : Bool → Block} {code : Program} {i j : ℕ}
    (h : At code i (loop A j i)) (b : Bool) : At code (addr A i b) (branch A i b) := by
  cases b
  · exact h.tail.left
  · simpa only [branch,List.length_append,List.length_cons,List.length_nil,addr,ite_true,
      Bool.false_eq_true,ite_false,← Nat.add_assoc] using h.tail.right

def registers (p : ℕ) (bits : Tape → List Bool) (xs : List Bool) :=
  tapes (Function.update bits 0 xs) (p-2).bits.reverse []

private theorem update (p : ℕ) (bits : Tape → List Bool) (xs ys : List Bool) :
    Function.update (registers p bits xs) 0 ys = registers p bits ys := by
  funext i; fin_cases i <;> rfl

variable (P)

def state (e : Fin n → ZMod p) (tail aux : List P.G) (bits : Tape → List Bool)
    (xs : List Bool) (i q : ℕ) : State P.G :=
  {pc := i, bits := registers p bits xs,main := envStack P e [] tail,aux := aux,queries := q}

omit [Fact p.Prime] in
private theorem round {code : Program} {A : Bool → Block} {i j : ℕ}
    (h : At code i (loop A j i)) {b : Bool} (ha : Update P (A b) C e v)
    (tail aux : List P.G) (bits : Tape → List Bool) (xs : List Bool) (q : ℕ) :
    ∃ (tail' : List P.G), ∃ t ≤ C*ell p+2, ∃ d ≤ C*ell p,
      run P .forward code (state P e tail aux bits (b::xs) i q) t =
        some (state P v tail' aux bits xs i (q+d)) := by
  have hh := located h b
  obtain ⟨tail',hu⟩ := ha tail aux
  obtain ⟨t,ht,d,hd,hr⟩ := hu code _ hh.left (Function.update bits 0 xs) q
  refine ⟨tail',1+t+1,by omega,d,hd,?_⟩
  apply seq_run P (seq_run P ?_ hr)
  · have hb : tapes (Function.update bits (0:Tape) xs) (p-2).bits.reverse [] 3 = [] := rfl
    simp only [run,Function.iterate_one,step,state,Bind.bind,Option.bind,hh.right.head,hb,pure]
    rfl

  · simp only [run,Function.iterate_one,step,state,Bind.bind,Option.bind,h.head,pure]
    have hb : registers p bits (b::xs) 0 = b::xs := rfl
    rw [hb]
    simp only [update]
    cases b <;> rfl
omit [Fact p.Prime] in
/-- Each iteration consumes exactly one bit. Tapes 1 and 2 are returned
unchanged and tape 3 is empty. Auxiliary labels are framed through. -/
theorem loop_correct {α : Type} (R : α → Fin n → ZMod p) (f : α → Bool → α)
    {A : Bool → Block} (ha : ∀ x b, Update P (A b) C (R x) (R (f x b)))
    {code : Program} {i j : ℕ} (h : At code i (loop A j i))
    (tail aux : List P.G) (bits : Tape → List Bool) (xs : List Bool) (x : α) (q : ℕ) :
    ∃ (tail' : List P.G), ∃ t ≤ xs.length * (C*ell p+2)+1, ∃ d ≤ xs.length * (C*ell p),
      run P .forward code (state P (R x) tail aux bits xs i q) t =
        some (state P (R (xs.foldl f x)) tail' aux bits [] j (q+d)) := by
  induction xs generalizing x tail q with
  | nil =>
    refine ⟨tail,1,by simp,0,Nat.zero_le _,?_⟩
    simp only [run,Function.iterate_one,step,state,Bind.bind,Option.bind,h.head,pure]
    rfl
  | cons b xs ih =>
    obtain ⟨v,t,ht,d,hd,hr⟩ := round P h (ha x b) tail aux bits xs q
    obtain ⟨v',t',ht',d',hd',hr'⟩ := ih v (f x b) (q+d)
    simp only [List.length_cons,Nat.succ_mul,List.foldl_cons]
    refine ⟨v',t+t',by omega,d+d',by omega,?_⟩
    rw [← add_assoc]
    exact seq_run P hr hr'

#print axioms loop_correct
end CDHDLog.Machine.Bank
