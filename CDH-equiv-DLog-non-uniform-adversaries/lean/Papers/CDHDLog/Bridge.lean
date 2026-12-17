import Reverse
import Circuits

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
p. 9. Conditional proof of Corollary 8. The still-open compiler property
below concerns arbitrary bounded machine runs, including incorrect programs.
-/
noncomputable section
namespace CDHDLog.Circuits
open Machine

/-- Canonical group semantics for running the machine at a given prime.
The circuit itself sees only the bit representations provided by the level. -/
def semantic (p : ℕ) (hp : p.Prime) : Presentation p where
  G := Multiplicative (ZMod p)
  g := Multiplicative.ofAdd 1
  label := Multiplicative.ofAdd
  power := by
    have : NeZero p := ⟨hp.ne_zero⟩
    intro a
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- Tape 3 holds the low-order bit first. -/
def decode (s : Bits) : ℕ := s.foldr Nat.bit 0

theorem decode_bits (n : ℕ) : decode n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    exact congrArg (Nat.bit b) ih

/-- Table size charges one order word and a unary length-delimited advice
string per distinct order, including a stop marker. -/
def tableSize (L : Level) (σ : ℕ → Bits) : ℕ :=
  ∑ q ∈ Finset.univ.image L.p, (L.width + 2 * (σ q).length + 1)

private theorem monotone_eval (T : Polynomial ℕ) : Monotone T.eval := by
  intro n m h
  induction T using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h k)

/-- A single polynomial clock suffices simultaneously for all public orders. -/
theorem clock {F : Levels} (he : Efficient F) (T : Polynomial ℕ) :
    ∃ B : Polynomial ℕ, ∀ n d, T.eval (ell ((F n).p d)) ≤ B.eval n := by
  obtain ⟨W, hw⟩ := he.width
  refine ⟨T.comp W, fun n d => ?_⟩
  rw [Polynomial.eval_comp]
  exact monotone_eval T ((Nat.clog_le_of_le_pow ((F n).fits d).le).trans (hw n))

/-- The order table is polynomial even if the description space is exponential. -/
theorem advice_budget {F : Levels} (he : Efficient F) (σ : ℕ → Bits)
    (hlen : ∀ q, q.Prime → (σ q).length ≤ 4 * ell q) :
    poly (fun n => tableSize (F n) σ) := by
  obtain ⟨W, hw⟩ := he.width
  obtain ⟨K, hk⟩ := he.orders
  refine ⟨K * (Polynomial.C 9 * W + Polynomial.C 1), fun n => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  calc
    _ ≤ ∑ _q ∈ Finset.univ.image (F n).p, (9 * W.eval n + 1) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hq
      have hw' : (F n).width ≤ W.eval n := hw n
      have h := hlen _ ((F n).prime d)
      have hs : ell ((F n).p d) ≤ (F n).width :=
        Nat.clog_le_of_le_pow ((F n).fits d).le
      omega
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (hk n)

/-- Generic simulation obligation. For an arbitrary program, a polynomial
clock and a polynomial advice table, compile the *observed output* of all
halting in-budget runs. No success condition on either program occurs here.
The two interfaces use the input and output layouts of Oracle.lean. -/
structure Compiles (F : Levels) : Prop where
  bitOutput : ∀ (code : Program) (B : Polynomial ℕ) (σ : ℕ → Bits),
    poly (fun n => tableSize (F n) σ) →
    ∃ C : Family, small C ∧ ∀ n, let L := F n
      ∀ d O, cdh L d O → ∀ a x, L.repr d a x →
      let P := semantic (L.p d) (L.prime d)
      ∀ t ≤ B.eval n, ∀ s,
        run P .forward code {bits := inputs (L.p d) (σ (L.p d)), main := [P.g, P.label a]} t = some s →
        code[s.pc]? = some .halt →
        (C n).eval O (L.desc d ++ x) = word L.width (decode (s.bits 3))
  groupOutput : ∀ (code : Program) (B : Polynomial ℕ),
    ∃ C : Family, small C ∧ ∀ n, let L := F n
      ∀ d O, dlog L d O → ∀ a b x y, L.repr d a x → L.repr d b y →
      let P := semantic (L.p d) (L.prime d)
      ∀ t ≤ B.eval n, ∀ s,
        run P .reverse code {bits := inputs (L.p d) [], main := [P.label a, P.label b, P.g]} t = some s →
        code[s.pc]? = some .halt → ∀ z, s.main.head? = some (P.label z) →
        L.repr d z ((C n).eval O (L.desc d ++ x ++ y))

/-- The forward transfer chooses one advice string for each order once,
before quantifying over public descriptions and valid oracle responses. -/
theorem compile_forward {F : Levels} (he : Efficient F) (hc : Compiles F)
    (hf : Forward) : LogFromCDH F := by
  obtain ⟨code, T, K, h⟩ := hf
  choose! σ hs ht using h
  obtain ⟨B,hB⟩ := clock he T
  obtain ⟨C,hC,sim⟩ := hc.bitOutput code B σ (advice_budget he σ hs)
  refine ⟨C,hC,?_⟩
  intro n L d O hd a x hx
  obtain ⟨s,hr,halt,_,out⟩ := ht _ (L.prime d) (semantic _ (L.prime d)) a
  rw [sim n d O hd a x hx _ (hB n d) s hr halt, out, decode_bits]
  rfl

/-- The reverse transfer uses the verified 19-instruction program. -/
theorem compile_reverse {F : Levels} (he : Efficient F) (hc : Compiles F) :
    CDHFromLog F := by
  obtain ⟨code,T,h⟩ := Machine.reverse
  obtain ⟨B,hB⟩ := clock he T
  obtain ⟨C,hC,sim⟩ := hc.groupOutput code B
  refine ⟨C,hC,?_⟩
  intro n L d O hd a b x y hx hy
  obtain ⟨s,hr,halt,_,out⟩ := h _ (L.prime d) (semantic _ (L.prime d)) a b
  exact sim n d O hd a b x y hx hy _ (hB n d) s hr halt _ out

theorem corollary8_of_compilation (compiler : ∀ F, Efficient F → Compiles F) :
    Corollary8 := by
  intro hf F he
  exact ⟨compile_forward he (compiler F he) hf, compile_reverse he (compiler F he)⟩

#print axioms advice_budget
#print axioms corollary8_of_compilation
end CDHDLog.Circuits
