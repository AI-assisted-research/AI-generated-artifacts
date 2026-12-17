import GroupLevel

/-! Fix one tape per numerical prime. Every description in its bucket
uses that same tape. Correctness is simultaneous for every input of
each description at which the original net meets the threshold. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical

abbrev Desc (L : Level) (p : ℕ) := {d : L.D // L.p d = p}
abbrev Scene (L : Level) (p : ℕ) := Desc L p × ZMod p × ZMod p

variable {L : Level} {n p k : ℕ}

def raw [Fact p.Prime] (S : Net) (d : Desc L p) : Nonuniform.Solver (ZMod p) :=
  fun x => rescue (label d.val d.property)
    (S.run (L.desc d.val ++ label d.val d.property x.1 ++ label d.val d.property x.2))

theorem raw_success [Fact p.Prime] (S : Net) (d : Desc L p) :
    cdhSuccess L d.val S ≤ Nonuniform.success (raw S d) := by
  obtain ⟨d,rfl⟩ := d
  rw [Nonuniform.success, Nonuniform.mean_prod]
  apply Nonuniform.mean_mono
  intro x
  apply Nonuniform.mean_mono
  intro y
  unfold Nonuniform.hit
  split_ifs with he he' <;> norm_num
  apply he'
  apply rescue_ok (label_inj d rfl)
  simpa only [label_refl,Nonuniform.target] using he

def atBucket (L : Level) (p : ℕ) (g : L.D → Prop) (E : Net) :=
  ∀ d : Desc L p, ∀ x y : ZMod p, g d.val →
    E.run (L.desc d.val ++ label d.val d.property x ++ label d.val d.property y) =
      label d.val d.property (x*y)

def bucketCost (l n k : ℕ) := 3+3*(Reader.work l n (Nonuniform.rounds k (6*l)+2*k)+l)

theorem Components.boost [Fact p.Prime] (C : Components L n)
    (S : Net) (hs : S.ordinary) (ht : S.cost ≤ n) (hp : p < 2 ^ L.width)
    (hb : Fintype.card (Nonuniform.Test (Desc L p) (ZMod p)) ≤ 2 ^ (6*L.width))
    (hk : 0 < k) :
    ∃ E : Net, E.ordinary ∧ E.cost ≤ bucketCost L.width n k ∧ E.outputs.length = L.width ∧
      atBucket L p (fun d => 1 / (k:ℝ) ≤ cdhSuccess L d S) E := by
  obtain ⟨t,htape,hfix⟩ := Nonuniform.common_tape
    (fun d : Desc L p => raw S d) k (6*L.width) hk hb
  let d := fun w : Scene L p => w.1.val
  let h := fun w : Scene L p => w.1.property
  let x := fun w : Scene L p => w.2.1
  let y := fun w : Scene L p => w.2.2
  let G := C.system d h hp
  let R := C.reader d h hp S hs ht
  have hx := R.descLength.join (G.len x)
  have hi := hx.join (G.len y)
  obtain ⟨hu,hy⟩ := (source_wires hi).split hx
  obtain ⟨ha,hx⟩ := hu.split R.descLength
  obtain ⟨B,hB,hw⟩ := R.boost ha hx hy k (Nat.le_add_left _ _)
    t (htape.trans (Nat.le_add_right _ _))
  obtain ⟨E,hE,hc,hl,he⟩ := finish hi (G.len _) hB hw
  refine ⟨E,hE,hc,hl,?_⟩
  intro a u v hgood
  have hh := he (a,u,v)
  change E.run _ = label a.val a.property
    (Nonuniform.amplify k t (raw S a) (u,v)) at hh
  rw [hfix a (hgood.trans (raw_success S a))]
    at hh
  exact hh

#print axioms Components.boost
end CDHDLog.Circuits.Compiler
