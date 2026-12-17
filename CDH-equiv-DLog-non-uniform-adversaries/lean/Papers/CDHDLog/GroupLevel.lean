import GroupBoost

/-! Instantiate the compiled operations on canonical descriptions.
No encoded element is hardwired per description. The generator is read
from the public block and all constants are obtained from that generator. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical

structure Components (L : Level) (n : ℕ) where
  mul : Net
  neg : Net
  eq : Net
  check : Net
  hm : mul.ordinary ∧ mul.cost ≤ n
  hn : neg.ordinary ∧ neg.cost ≤ n
  he : eq.ordinary ∧ eq.cost ≤ n
  hv : check.ordinary ∧ check.cost ≤ n
  canon : ∀ d a x y, L.repr d a x → L.repr d a y → x = y
  ops : ∀ d a b x y, L.repr d a x → L.repr d b y →
    L.repr d (a + b) (mul.run (L.desc d ++ x ++ y)) ∧
    L.repr d (-a) (neg.run (L.desc d ++ x)) ∧
    eq.run (L.desc d ++ x ++ y) = [decide (a = b)]
  validate : ∀ d x, x.length = L.width →
    (check.run (L.desc d ++ x) = [true] ↔ ∃ a, L.repr d a x)

variable {L : Level} {n p : ℕ}

theorem repr_enc (L : Level) (d : L.D) (x : ZMod (L.p d)) :
    L.repr d x (L.encode d x) := (L.full d x).choose_spec

theorem enc_length (L : Level) (d : L.D) (x : ZMod (L.p d)) :
    (L.encode d x).length = L.width := L.length d x _ (repr_enc L d x)

theorem desc_length (L : Level) (d : L.D) : (L.desc d).length = 3*L.width := by
  simp only [Level.desc,List.length_append,word_length,L.tag_length,L.length d 1 _ (L.gen d)]
  omega

def label (d : L.D) (h : L.p d = p) (x : ZMod p) :=
  L.encode d (ZMod.ringEquivCongr h.symm x)

theorem label_refl (d : L.D) (x : ZMod (L.p d)) : label (L:=L) d rfl x = L.encode d x := by
  simp [label]

theorem label_inj (d : L.D) (h : L.p d = p) : Function.Injective (label (L:=L) d h) := by
  intro x y he
  apply (ZMod.ringEquivCongr h.symm).injective
  apply L.unique d _ _ _ (repr_enc L d _)
  rw [show L.encode d _ = L.encode d _ from he]
  exact repr_enc L d _

namespace Components
variable {Ω : Type} (C : Components L n) (d : Ω → L.D) (h : ∀ w, L.p (d w) = p)
    (hp : p < 2 ^ L.width)

def system : GroupOps Ω p L.width n where
  pub w := L.desc (d w)
  encode w := label (d w) (h w)
  width w _ := enc_length _ _ _
  injective w := label_inj _ (h w)
  fits := hp
  generator A ha := by
    have hh : (fun w => label (d w) (h w) 1) = fun w => L.generator (d w) := by
      funext w
      rw [label,map_one]
      exact C.canon _ _ _ _ (repr_enc L _ _) (L.gen _)
    rw [hh]
    have hl : Len (fun w => word L.width (L.p (d w))) L.width := fun _ => word_length _ _
    have hg : Len (fun w => L.generator (d w)) L.width := fun _ => L.length _ _ _ (L.gen _)
    have h₁ : Wires A (join (join (fun w => word L.width (L.p (d w))) (fun w => L.generator (d w)))
        (fun w => L.tag (d w))) := ha
    exact ((h₁.split (hl.join hg)).1.split hl).2
  mul A ha x y hx hy := by
    have hl : Len (fun w => L.desc (d w)) (3*L.width) := fun _ => desc_length _ _
    have lx : Len (fun w => label (d w) (h w) (x w)) L.width := fun _ => enc_length _ _ _
    have ly : Len (fun w => label (d w) (h w) (y w)) L.width := fun _ => enc_length _ _ _
    obtain ⟨B,hB,hb⟩ := run_net A silence _ C.hm.1 ((ha.join hx hl).join hy (hl.join lx))
      ((hl.join lx).join ly)
    refine ⟨B,hB.mono C.hm.2,?_⟩
    convert hb using 1
    funext w
    simp only [label,join,map_add]
    exact C.canon _ _ _ _ (repr_enc _ _ _) (C.ops _ _ _ _ _ (repr_enc _ _ _) (repr_enc _ _ _)).1
  inv A ha x hx := by
    have hl : Len (fun w => L.desc (d w)) (3*L.width) := fun _ => desc_length _ _
    have lx : Len (fun w => label (d w) (h w) (x w)) L.width := fun _ => enc_length _ _ _
    obtain ⟨B,hB,hb⟩ := run_net A silence _ C.hn.1 (ha.join hx hl) (hl.join lx)
    refine ⟨B,hB.mono C.hn.2,?_⟩
    convert hb using 1
    funext w
    simp only [label,join,map_neg]
    exact C.canon _ _ _ _ (repr_enc _ _ _) (C.ops _ _ _ _ _ (repr_enc _ _ _) (L.gen _)).2.1
  eq A ha x y hx hy := by
    have hl : Len (fun w => L.desc (d w)) (3*L.width) := fun _ => desc_length _ _
    have lx : Len (fun w => label (d w) (h w) (x w)) L.width := fun _ => enc_length _ _ _
    have ly : Len (fun w => label (d w) (h w) (y w)) L.width := fun _ => enc_length _ _ _
    have hh := invoke (O:=silence) _ C.he.1 ((ha.join hx hl).join hy (hl.join lx))
      ((hl.join lx).join ly) 0
    convert hh.mono C.he.2 using 1
    funext w
    simp only [label,read,join]
    rw [(C.ops _ _ _ _ _ (repr_enc _ _ _) (repr_enc _ _ _)).2.2]
    simp

def reader [Fact p.Prime] (S : Net) (hs : S.ordinary) (ht : S.cost ≤ n) :
    Reader (C.system d h hp) where
  query := S
  validator := C.check
  ordinary := hs
  validOrd := C.hv.1
  queryCost := ht
  validCost := C.hv.2
  descLength _ := desc_length _ _
  correct w y hy := by
    change C.check.run (L.desc (d w) ++ y) = [true] ↔ ∃ z, y = label (d w) (h w) z
    rw [C.validate _ _ hy]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨t,rfl⟩ := (ZMod.ringEquivCongr (h w).symm).surjective z
      exact ⟨t,C.canon _ _ _ _ hz (repr_enc _ _ _)⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,repr_enc _ _ _⟩

#print axioms reader
end Components
end CDHDLog.Circuits.Compiler
