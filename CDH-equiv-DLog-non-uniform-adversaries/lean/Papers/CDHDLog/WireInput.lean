import WireLoop

/-! Initial assignments and the order-indexed advice lookup.
Every requested tape bit is a truth table on the polynomially many
orders, even when the set of descriptions is exponential. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open Machine
open scoped Classical

structure Request (L : Level) (dir : Direction) where
  d : L.D
  q : Bits → Bits
  a : ZMod (L.p d)
  b : ZMod (L.p d)
  x : Bits
  y : Bits
  hx : L.repr d a x
  hy : L.repr d b y
  valid : correctOracle dir L d q

variable {L : Level} {dir : Direction}
namespace Request

def desc (r : Request L dir) := L.desc r.d
def order (r : Request L dir) := L.p r.d

def raw (r : Request L dir) :=
  match dir with
  | .forward => r.desc ++ r.x
  | .reverse => r.desc ++ r.x ++ r.y

theorem descLen : Len (@desc L dir) (3*L.width) := by
  intro r
  simp only [desc,Level.desc,List.length_append,word_length,L.length _ 1 _ (L.gen _),L.tag_length]
  omega

def input (L : Level) (dir : Direction) : Bank (Request L dir) where
  data := raw
  size := match dir with
    | .forward => 4*L.width
    | .reverse => 5*L.width
  length r := by
    have hd := descLen r
    have hx := L.length _ _ _ r.hx
    have hy := L.length _ _ _ r.hy
    cases dir <;> simp only [raw,List.length_append,hd,hx,hy] <;> omega

theorem parts :
    Wires (input L dir) (@desc L dir) ∧ Wires (input L dir) (@x L dir) ∧
    (dir = .reverse → Wires (input L dir) (@y L dir)) := by
  have hw : Wires (input L dir) (@raw L dir) := fun i => ⟨i,rfl⟩
  have hx : Len (@x L dir) L.width := fun r => L.length _ _ _ r.hx
  cases dir with
  | forward =>
    have h := Wires.split (u:=@desc L .forward) (v:=@x L .forward) hw descLen
    exact ⟨h.1,h.2,by simp⟩
  | reverse =>
    have h := Wires.split (u:=join (@desc L .reverse) x) (v:=y) hw (descLen.join hx)
    have h' := h.1.split descLen
    exact ⟨h'.1,h'.2,fun _ => h.2⟩

theorem order_gen :
    Wires (input L dir) (fun r => word L.width r.order) ∧
    Wires (input L dir) (fun r => L.generator r.d) := by
  let p := fun r : Request L dir => word L.width r.order
  let g := fun r : Request L dir => L.generator r.d
  have hl : Len p L.width := fun _ => word_length _ _
  have hg : Len g L.width := fun r => L.length _ 1 _ (L.gen _)
  have he : Wires (input L dir) (join (join p g) (fun r => L.tag r.d)) := parts.1
  exact (he.split (hl.join hg)).1.split hl

def orderCost (k w : ℕ) := k*(w*12+21)+3

theorem lookup (f : ℕ → Bool) : Can (@q L dir) (input L dir)
    (orderCost (Finset.univ.image L.p).card L.width) (fun r => f r.order) := by
  let l := (Finset.univ.image L.p).toList
  let pred := fun i (r : Request L dir) => decide (word L.width r.order = word L.width i) && f i
  have ht (i : ℕ) (_ : i ∈ l) : Can (@q L dir) (input L dir) (L.width*12+12) (pred i) := by
    have hh := equal_fixed (O:=@q L dir) (word L.width i) (word_length _ _)
      (n:=0) (order_gen.1.ready) (fun _ => word_length _ _)
    exact (band hh (constant (f i))).mono (by omega)
  have he : (fun r : Request L dir => f r.order) = fun r => l.any (fun i => pred i r) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,pred,Bool.and_eq_true,decide_eq_true_eq,l,Finset.mem_toList]
    constructor
    · intro h
      exact ⟨r.order,Finset.mem_image_of_mem L.p (Finset.mem_univ _),rfl,h⟩
    rintro ⟨i,hi,he,hf⟩
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hi
    have hd := congrArg decode he
    unfold order at *
    rw [decode_word (L.fits _),decode_word (L.fits _)] at hd
    exact hd.symm ▸ hf
  rw [he]
  simpa [l,orderCost,add_assoc] using any_bits l pred ht

#print axioms lookup
end Request
end CDHDLog.Circuits.Compiler
