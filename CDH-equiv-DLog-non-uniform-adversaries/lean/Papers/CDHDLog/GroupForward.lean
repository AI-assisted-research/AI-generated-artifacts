import PickOrder

/-! Replace each CDH gate by the ordinary net obtained by common-tape
amplification. Correctness is required only on qualifying descriptions. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical
variable {L : Level} {n k : ℕ}

def boostedCost (l n k r : ℕ) := selectCost l (bucketCost l n k) r

theorem Components.boosted (C : Components L n)
    (S : Net) (hs : S.ordinary) (ht : S.cost ≤ n) (hk : 0 < k) :
    ∃ D : Net, D.ordinary ∧ D.cost ≤ boostedCost L.width n k (Finset.univ.image L.p).card ∧
      ∀ d, 1 / (k:ℝ) ≤ cdhSuccess L d S → cdh L d (fun x => D.run (L.desc d ++ x)) := by
  let g := fun w : Pairs L => 1 / (k:ℝ) ≤ cdhSuccess L w.1 S
  have hh (o : L.Orders) : ∃ E : Net, E.ordinary ∧ E.cost ≤ bucketCost L.width n k ∧
      E.outputs.length = L.width ∧
      ∀ w : Pairs L, index L w.1 = o → g w → E.run (arguments w) = product w := by
    let : Fact o.val.Prime := ⟨(L.order_properties o).1⟩
    obtain ⟨E,hE,hc,hl,he⟩ := C.boost S hs ht (L.order_properties o).2 (L.test_bound o) hk
    refine ⟨E,hE,hc,hl,?_⟩
    rintro ⟨d,x,y⟩ rfl hg
    have e : E.run (L.desc d ++ label d rfl x ++ label d rfl y) = label d rfl (x*y) :=
      he ⟨d,rfl⟩ x y hg
    simpa only [label_refl,arguments,product] using e
  obtain ⟨D,hD,hc,he⟩ := merge g hh
  refine ⟨D,hD,hc,?_⟩
  intro d hd a b x y hx hy
  simp only [C.canon d a x _ hx (repr_enc _ _ _), C.canon d b y _ hy (repr_enc _ _ _),
    ← List.append_assoc]
  change L.repr d (a*b) (D.run (arguments (L:=L) ⟨d,a,b⟩))
  rw [he _ hd]
  exact repr_enc _ _ _

def forwardCost (l n k r c : ℕ) := 3+3*(c*(boostedCost l n k r+1)+c)

theorem Components.logarithm (C : Components L n)
    (S : Net) (hs : S.ordinary) (ht : S.cost ≤ n) (hk : 0 < k)
    (A : Net) (ha : ∀ d O, cdh L d O → ∀ a x, L.repr d a x →
      A.eval O (L.desc d ++ x) = L.residue d a) :
    ∃ E : Net, E.ordinary ∧
      E.cost ≤ forwardCost L.width n k (Finset.univ.image L.p).card A.cost ∧
      ∀ d, 1 / (k:ℝ) ≤ cdhSuccess L d S → ∀ a, logCorrect L d E a := by
  obtain ⟨D,hD,hc,he⟩ := C.boosted S hs ht hk
  let Ω := Σ d : L.D, ZMod (L.p d)
  let z := fun w : Ω => L.desc w.1
  let u := fun w : Ω => L.encode w.1 w.2
  have hz : Len z (3*L.width) := fun _ => desc_length _ _
  have hu : Len u L.width := fun _ => enc_length _ _ _
  obtain ⟨E,hE,hc',h⟩ := substitute A D hD hz hu
  refine ⟨E,hE,hc'.trans ?_,fun d hd a => ?_⟩
  · have := Nat.mul_le_mul_left A.cost (Nat.add_le_add_right hc 1)
    unfold forwardCost
    omega
  · exact (h ⟨d,a⟩).trans (ha d _ (he d hd) a _ (repr_enc _ _ _))

#print axioms Components.logarithm
end CDHDLog.Circuits.Compiler
