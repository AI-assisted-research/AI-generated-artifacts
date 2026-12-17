import Oracle

/-!
CDH–DLog, PDF pp. 9–10. Candidate circuit semantics and statements.
Gates read earlier wires (an out-of-range index reads false) and append
their outputs. Gate count plus wiring and output lengths is charged.
-/
noncomputable section
namespace CDHDLog.Circuits
open scoped Classical

abbrev Bits := List Bool

inductive Gate
  | nand (i j : ℕ)
  | ask (arg : List ℕ) (width : ℕ)

def Gate.cost : Gate → ℕ
  | .nand _ _ => 3
  | .ask xs n => 1 + xs.length + n

def selectBits (s : Bits) (indices : List ℕ) := indices.map fun i => s[i]?.getD false

def Gate.step (O : Bits → Bits) (s : Bits) : Gate → Bits
  | .nand i j => s ++ [!(s[i]?.getD false && s[j]?.getD false)]
  | .ask xs n => s ++ selectBits (O (selectBits s xs)) (List.range n)

structure Net where
  gates : List Gate
  outputs : List ℕ

def Net.eval (C : Net) (O : Bits → Bits) (input : Bits) : Bits :=
  selectBits (C.gates.foldl (Gate.step O) input) C.outputs

def Net.cost (C : Net) := (C.gates.map Gate.cost).sum + C.outputs.length

def Net.ordinary (C : Net) : Prop :=
  ∀ xs n, Gate.ask xs n ∉ C.gates

def Net.run (C : Net) (input : Bits) := C.eval (fun _ => []) input

def poly (s : ℕ → ℕ) := ∃ P : Polynomial ℕ, ∀ n, s n ≤ P.eval n

abbrev Family := ℕ → Net
def small (C : Family) := poly (fun n => (C n).cost)
def plain (C : Family) := small C ∧ ∀ n, (C n).ordinary

/-- Fixed-width little-endian binary representation, padded on the right. -/
def word (w x : ℕ) : Bits := (List.range w).map x.testBit

/-- Each public description determines a represented group in exponent
coordinates. A group element can have several encodings before §6.1.
The circuit receives the order, a representative of g, and the public tag. -/
structure Level where
  D : Type
  [finite : Fintype D]
  width : ℕ
  p : D → ℕ
  prime : ∀ d, (p d).Prime
  fits : ∀ d, p d < 2 ^ width
  tag : D → Bits
  tag_length : ∀ d, (tag d).length = width
  generator : D → Bits
  repr : ∀ d, ZMod (p d) → Bits → Prop
  full : ∀ d a, ∃ s, repr d a s
  gen : ∀ d, repr d 1 (generator d)
  length : ∀ d a s, repr d a s → s.length = width
  unique : ∀ d a b s, repr d a s → repr d b s → a = b
  public_unique : Function.Injective (fun d => word width (p d) ++ generator d ++ tag d)

attribute [instance] Level.finite

def Level.desc (L : Level) (d : L.D) :=
  word L.width (L.p d) ++ L.generator d ++ L.tag d

def Level.residue (L : Level) (d : L.D) (x : ZMod (L.p d)) :=
  word L.width x.val

abbrev Levels := ℕ → Level

/-- The order count, and not the description count, must be polynomial. -/
structure Efficient (F : Levels) : Prop where
  width : poly (fun n => (F n).width)
  orders : poly (fun n => (Finset.univ.image (F n).p).card)
  operations : ∃ mul inv eq : Family, plain mul ∧ plain inv ∧ plain eq ∧
    ∀ n, let L := F n
         ∀ d a b x y, L.repr d a x → L.repr d b y →
           L.repr d (a + b) ((mul n).run (L.desc d ++ x ++ y)) ∧
           L.repr d (-a) ((inv n).run (L.desc d ++ x)) ∧
           (eq n).run (L.desc d ++ x ++ y) = [decide (a = b)]

/-- Oracle validity is only required on representations of group elements. -/
def cdh (L : Level) (d : L.D) (O : Bits → Bits) : Prop :=
  ∀ a b x y, L.repr d a x → L.repr d b y → L.repr d (a*b) (O (x ++ y))

def dlog (L : Level) (d : L.D) (O : Bits → Bits) : Prop :=
  ∀ a x, L.repr d a x → O x = L.residue d a

def LogFromCDH (F : Levels) : Prop :=
  ∃ C : Family, small C ∧ ∀ n, let L := F n
    ∀ d O, cdh L d O → ∀ a x, L.repr d a x →
      (C n).eval O (L.desc d ++ x) = L.residue d a

def CDHFromLog (F : Levels) : Prop :=
  ∃ C : Family, small C ∧ ∀ n, let L := F n
    ∀ d O, dlog L d O → ∀ a b x y, L.repr d a x → L.repr d b y →
      L.repr d (a*b) ((C n).eval O (L.desc d ++ x ++ y))

def Corollary8 : Prop :=
  Forward → ∀ F, Efficient F → LogFromCDH F ∧ CDHFromLog F

structure Canonical (F : Levels) : Prop extends Efficient F where
  canonical : ∀ n d a x y, (F n).repr d a x → (F n).repr d a y → x = y
  validation : ∃ V : Family, plain V ∧ ∀ n d x, x.length = (F n).width →
    ((V n).run ((F n).desc d ++ x) = [true] ↔ ∃ a, (F n).repr d a x)

structure Law (L : Level) where
  mass : L.D → ℝ
  nn : ∀ d, 0 ≤ mass d
  total : ∑ d, mass d = 1

def mean {α : Type} [Fintype α] (f : α → ℝ) :=
  (∑ i, f i) / Fintype.card α

def Level.encode (L : Level) (d : L.D) (a : ZMod (L.p d)) := (L.full d a).choose

/-- Failure to return the required encoding counts as failure. -/
def cdhSuccess (L : Level) (d : L.D) (C : Net) : ℝ :=
  letI : NeZero (L.p d) := ⟨(L.prime d).ne_zero⟩
  mean fun a => mean fun b =>
    if C.run (L.desc d ++ L.encode d a ++ L.encode d b) = L.encode d (a*b) then 1 else 0

def logCorrect (L : Level) (d : L.D) (C : Net) (a : ZMod (L.p d)) :=
  C.run (L.desc d ++ L.encode d a) = L.residue d a

def logSuccess (L : Level) (d : L.D) (C : Net) : ℝ :=
  letI : NeZero (L.p d) := ⟨(L.prime d).ne_zero⟩
  mean fun a => if logCorrect L d C a then 1 else 0

def often (s : ℕ → ℝ) : Prop :=
  ∃ P : Polynomial ℕ, (∀ n, 0 < P.eval n) ∧
    ∀ N : ℕ, ∃ n ≥ N, 1 / ((P.eval n : ℕ) : ℝ) ≤ s n

def breaks (F : Levels) (μ : ∀ n, Law (F n))
    (success : (L : Level) → L.D → Net → ℝ) : Prop :=
  ∃ C : Family, plain C ∧ often fun n => ∑ d, (μ n).mass d * success (F n) d (C n)

/-- A family chosen before sampling must work at all qualifying parameters. -/
def fixedGroup (F : Levels) : Prop :=
  ∀ (g : ∀ n, (F n).D) (A : Family), plain A →
    ∀ k : ℕ → ℕ, poly k → (∀ n, 0 < k n) →
      ∃ B : Family, plain B ∧ ∀ n, 1 / (k n : ℝ) ≤ cdhSuccess (F n) (g n) (A n) →
        ∀ a, logCorrect (F n) (g n) (B n) a

/-- Theorem 10 in concrete circuit semantics. The bridge to the supplied
abstract Nonuniform.CircuitModel is a separate, unproved obligation. -/
def Theorem10 : Prop :=
  Forward → ∀ F, Canonical F →
    (∀ μ : ∀ n, Law (F n), breaks F μ cdhSuccess ↔ breaks F μ logSuccess) ∧ fixedGroup F

end CDHDLog.Circuits
