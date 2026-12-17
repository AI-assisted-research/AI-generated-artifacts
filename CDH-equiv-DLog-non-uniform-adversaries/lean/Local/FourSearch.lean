import FourElements
import AdviceData

/-! Public finite search restricted to exactly the p⁴ coefficient
tuples. Time for this selection is outside the online bound, as in
the manuscript. Provisional, lean_coder. -/
namespace CDHDLog.Machine.Test

def tuples (p : ℕ) : List (Fin 4 → ZMod p) :=
  let R := List.range p
  R.flatMap fun (i : ℕ) => R.flatMap fun (j : ℕ) => R.flatMap fun (k : ℕ) =>
    R.map fun (l : ℕ) => ![(i : ZMod p),j,k,l]

theorem length_tuples (p : ℕ) : (tuples p).length = p^4 := by
  have h {α β : Type} (l : List α) (f : α → List β) (n : ℕ)
      (e : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length*n := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,e,add_mul,add_comm]
  unfold tuples
  dsimp only
  rw [show p^4 = p*(p*(p*p)) by ring]
  apply Eq.trans (h _ _ (p*(p*p)) ?_) (by simp)
  intro i
  apply Eq.trans (h _ _ (p*p) ?_) (by simp)
  intro j
  apply Eq.trans (h _ _ p ?_) (by simp)
  simp

theorem mem_tuples {p : ℕ} [Fact p.Prime] (a : Fin 4 → ZMod p) : a ∈ tuples p := by
  refine List.mem_flatMap.mpr ⟨(a 0).val,List.mem_range.mpr (a 0).val_lt,?_⟩
  refine List.mem_flatMap.mpr ⟨(a 1).val,List.mem_range.mpr (a 1).val_lt,?_⟩
  refine List.mem_flatMap.mpr ⟨(a 2).val,List.mem_range.mpr (a 2).val_lt,?_⟩
  refine List.mem_map.mpr ⟨(a 3).val,List.mem_range.mpr (a 3).val_lt,?_⟩
  funext i
  fin_cases i <;> simp

/-- Executable form of the four padded coefficient words. -/
def encode {p : ℕ} (a : Fin 4 → ZMod p) : List Bool :=
  let w := fun x : ZMod p => x.val.bits ++ List.replicate (ell p - x.val.bits.length) false
  w (a 3) ++ (w (a 2) ++ (w (a 1) ++ (w (a 0) ++ [])))

theorem encode_eq {p : ℕ} [Fact p.Prime] (a : Fin 4 → ZMod p) : encode a = advice a := rfl

theorem nodup_words (p : ℕ) [Fact p.Prime] : ((tuples p).map encode).Nodup := by
  classical
  have hi : Function.Injective (encode (p := p)) := by
    intro a b he
    simpa only [encode_eq,parse_advice] using congrArg (parse p) he
  apply List.Nodup.map hi
  have h : (tuples p).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall (fun a => List.mem_toFinset.mpr (mem_tuples a))
  rw [← Multiset.coe_nodup,← Multiset.toFinset_card_eq_card_iff_nodup]
  change (tuples p).toFinset.card = (tuples p).length
  rw [h,Finset.card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin,length_tuples]

def Data.four (D : Data) (p : ℕ) :=
  (tuples p).find? fun a =>
    verify p D.code (cost D.terms (ell p)) (D.factor * ell p ^ 4) (encode a)

theorem four_iff {p : ℕ} [hp : Fact p.Prime] (D : Data) :
    (D.four p).isSome = true ↔ ∃ a : Fin 4 → ZMod p,
      ∀ (P : Presentation p) (x : ZMod p), solvesLog P D.code x (advice a)
        (cost D.terms (ell p)) (D.factor * ell p ^ 4) := by
  rw [Data.four,List.find?_isSome]
  constructor
  · rintro ⟨a,_,hv⟩
    rw [encode_eq] at hv
    exact ⟨a,fun P => (verify_iff P ..).mp hv⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,mem_tuples _,(verify_iff (Circuits.semantic p hp.out) ..).mpr (ha _)⟩

/-- One finite description provides the four public elements at every
prime. The asserted clock bounds only the single online program. -/
def Selected : Prop :=
  ∃ (D : Data) (time : Polynomial ℕ), (∀ n, cost D.terms n = time.eval n) ∧
    ∀ p : ℕ, p.Prime → ∃ a : Fin 4 → ZMod p, D.four p = some a ∧
      (encode a).length = 4 * ell p ∧
      ∀ (P : Presentation p) (x : ZMod p),
        solvesLog P D.code x (encode a) (time.eval (ell p)) (D.factor * ell p ^ 4)

theorem selected_iff : Selected ↔ FourElements := by
  constructor
  · rintro ⟨D,time,_,h⟩
    refine ⟨D.code,time,D.factor,fun p hp => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,_,hs,ha⟩ := h p hp
    exact ⟨a,hs,ha⟩
  · rintro ⟨code,time,C,h⟩
    obtain ⟨l,hl⟩ := terms_of_polynomial time
    let D : Data := ⟨code,l,C⟩
    refine ⟨D,time,hl,fun p hp => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have he : (D.four p).isSome = true := by
      obtain ⟨a,_,ha⟩ := h p hp
      apply (four_iff D).mpr
      exact ⟨a,by simpa only [D,hl] using ha⟩
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp he
    refine ⟨a,ha,advice_length a,fun P => ?_⟩
    unfold Data.four at ha
    rw [← hl]
    have hv := List.find?_some ha
    exact (verify_iff P ..).mp hv

#print axioms length_tuples
#print axioms nodup_words
#print axioms selected_iff
end CDHDLog.Machine.Test
