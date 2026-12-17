import Nonuniform
import Bridge

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§6. Interface to the uploaded Nonuniform.lean, SHA-256
4ac5ce4aa37620a632cdca3693b4be1e1276d7e1630f50d52d637747da37401a.
The order partition, polynomial indexing budgets and reduction below do
not assume any circuit compiler. Realizing the CircuitModel size predicates
and transferring success through encoded wires are separate obligations.
-/
noncomputable section
namespace CDHDLog.Circuits
open Machine
open scoped Classical

namespace Level
variable (L : Level)

/-- Numerical orders, with one bucket for all descriptions sharing an order. -/
abbrev Orders := ↥(Finset.univ.image L.p)

theorem order_properties (o : L.Orders) : o.val.Prime ∧ o.val < 2 ^ L.width := by
  obtain ⟨d, _, he⟩ := Finset.mem_image.mp o.property
  rw [← he]
  exact ⟨L.prime d, L.fits d⟩

def bucket (o : L.Orders) : Nonuniform.OrderData :=
  have : Fact o.val.Prime := ⟨(L.order_properties o).1⟩
  {K := ZMod o.val, D := {d : L.D // L.p d = o.val}}

/-- Inject the public descriptions into fixed-length words.
Each description has three fields of the given width. -/
theorem description_bound : Fintype.card L.D ≤ 2 ^ (3 * L.width) := by
  let f : L.D → List.Vector Bool (3 * L.width) := fun d =>
    ⟨L.desc d, by
      simp only [desc, word, List.length_append, List.length_map, List.length_range,
        L.length d 1 _ (L.gen d), L.tag_length]
      omega⟩
  have hf : Function.Injective f := by
    intro x y he
    exact L.public_unique (congrArg Subtype.val he)
  simpa using Fintype.card_le_of_injective f hf

/-- Each simultaneous correctness test indexes a description and three
residues. Six width-sized words suffice, even for exponential buckets. -/
theorem test_bound (o : L.Orders) :
    Fintype.card (Nonuniform.Test (L.bucket o).D (L.bucket o).K) ≤ 2 ^ (6 * L.width) := by
  have : Fact o.val.Prime := ⟨(L.order_properties o).1⟩
  have hd : Fintype.card (L.bucket o).D ≤ 2 ^ (3 * L.width) :=
    (Fintype.card_le_of_injective (fun d : {d : L.D // L.p d = o.val} => d.val)
      Subtype.val_injective).trans L.description_bound
  have hk : Fintype.card (L.bucket o).K ≤ 2 ^ L.width := by
    change Fintype.card (ZMod o.val) ≤ _
    rw [ZMod.card]
    exact (L.order_properties o).2.le
  unfold Nonuniform.Test Nonuniform.Pair
  simp only [Fintype.card_prod]
  apply le_trans (Nat.mul_le_mul hd (Nat.mul_le_mul (Nat.mul_le_mul hk hk) hk))
  simp only [← pow_add]
  exact le_of_eq (congrArg (fun n : ℕ => 2^n) (by omega))

def abstractLevel : Nonuniform.Level where
  O := L.Orders
  data := L.bucket
  b := 6 * L.width
  tests := L.test_bound

/-- Regrouping by order preserves every public description exactly once. -/
def regroup : L.abstractLevel.Public ≃ L.D where
  toFun x := x.2.val
  invFun d := ⟨⟨L.p d, Finset.mem_image_of_mem _ (Finset.mem_univ d)⟩, ⟨d, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨o, ho⟩, ⟨d, hd⟩⟩
    change L.p d = o at hd
    subst o
    rfl
  right_inv _ := rfl
end Level

theorem index_budgets {F : Levels} (he : Efficient F) :
    Nonuniform.Poly (fun n => Fintype.card (F n).abstractLevel.O) ∧
    Nonuniform.Poly (fun n => (F n).abstractLevel.b) := by
  constructor
  · obtain ⟨K,hK⟩ := he.orders
    refine ⟨K, fun n => ?_⟩
    change Fintype.card (F n).Orders ≤ _
    rw [Fintype.card_coe]
    exact hK n
  · exact (Nonuniform.poly_const 6).mul (show Nonuniform.Poly _ from he.width)

section Oracle
variable {p : ℕ} (P : Presentation p)

/-- Intercept each CDH instruction with a supplied solver on exponent
coordinates. All nonquery transitions are unchanged. -/
def suppliedStep (code : Program) (A : Nonuniform.Solver (ZMod p))
    (s : State P.G) : Option (State P.G) :=
  match code[s.pc]? with
  | some (.query next) =>
    match s.main with
    | x :: y :: xs =>
      some {s with pc := next, queries := s.queries + 1, main := P.label (A (P.label.symm x, P.label.symm y)) :: xs}
    | _ => none
  | _ => step P .forward code s

theorem supplied_target [Fact p.Prime] (code : Program) :
    suppliedStep P code Nonuniform.target = step P .forward code := by
  funext s
  unfold suppliedStep
  cases h : code[s.pc]? with
  | none => rfl
  | some cmd =>
    cases cmd <;> try rfl
    unfold step
    rw [h]
    cases s.main with
    | nil => simp
    | cons x xs =>
      cases xs <;> simp [Nonuniform.target]

/-- Total, including on malformed advice and broken oracles. A stuck run
returns zero. Otherwise the low-endian output tape is reduced modulo p. -/
def suppliedRun (code : Program) (T : Polynomial ℕ) (σ : Bits)
    (A : Nonuniform.Solver (ZMod p)) (x : ZMod p) : ZMod p :=
  let s : State P.G := {bits := inputs p σ, main := [P.g, P.label x]}
  let out := (fun st : Option (State P.G) => st.bind (suppliedStep P code A))^[T.eval (ell p)] (some s)
  match out with
  | some t => (decode (t.bits 3) : ZMod p)
  | none => 0

theorem supplied_correct [Fact p.Prime] (code : Program) (T : Polynomial ℕ)
    (σ : Bits) (x : ZMod p) (budget : ℕ)
    (h : solvesLog P code x σ (T.eval (ell p)) budget) :
    suppliedRun P code T σ Nonuniform.target x = x := by
  obtain ⟨s,hr,_,_,out⟩ := h
  unfold suppliedRun
  rw [supplied_target]
  unfold run at hr
  simp only [hr, out, decode_bits, ZMod.natCast_zmod_val]
end Oracle

/-- A fixed machine and clock implement the reduction for every level.
The uploaded interface has one bit budget per level, hence width bounds
all order-specific lengths. The precise 4ℓ guarantee is used before widening. -/
theorem instantiate (hf : Forward) :
    ∃ (code : Program) (T : Polynomial ℕ), ∀ L : Level, ∃ R : L.abstractLevel.Reduction,
      R.bits = L.width ∧
      ∀ o σ d A x, R.run o σ d A x =
        suppliedRun (semantic o.val (L.order_properties o).1) code T σ A x := by
  obtain ⟨code,T,K,h⟩ := hf
  refine ⟨code,T,fun L => ?_⟩
  let runner : (o : L.Orders) → Bits → (L.bucket o).D →
      Nonuniform.Solver (ZMod o.val) → ZMod o.val → ZMod o.val :=
    fun o σ _ => suppliedRun (semantic o.val (L.order_properties o).1) code T σ
  refine ⟨⟨L.width, runner, ?_⟩, rfl, fun _ _ _ _ _ => rfl⟩
  intro o
  have hp := (L.order_properties o).1
  have : Fact (Nat.Prime o.val) := ⟨hp⟩
  obtain ⟨σ,hlen,hexact⟩ := h _ hp
  have hw : ell o.val ≤ L.width := Nat.clog_le_of_le_pow (L.order_properties o).2.le
  refine ⟨σ, hlen.trans (Nat.mul_le_mul_left 4 hw), ?_⟩
  intro d x
  exact supplied_correct (semantic o.val hp) code T σ x _ (hexact _ x)

#print axioms Level.test_bound
#print axioms index_budgets
#print axioms supplied_correct
#print axioms instantiate
end CDHDLog.Circuits
