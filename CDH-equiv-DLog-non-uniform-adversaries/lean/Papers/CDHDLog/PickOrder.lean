import BoostBucket

/-! Merge the per-order nets using only the public order word.
The size is linear in the number of distinct orders. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical
variable {L : Level} {t : ℕ}

abbrev Pairs (L : Level) := Σ d : L.D, ZMod (L.p d) × ZMod (L.p d)
def key (w : Pairs L) := word L.width (L.p w.1)
def arguments (w : Pairs L) :=
  L.desc w.1 ++ L.encode w.1 w.2.1 ++ L.encode w.1 w.2.2
def product (w : Pairs L) := L.encode w.1 (w.2.1*w.2.2)
def index (L : Level) (d : L.D) : L.Orders :=
  ⟨L.p d,Finset.mem_image_of_mem _ (Finset.mem_univ d)⟩

theorem key_len : Len (key (L:=L)) L.width := fun _ => word_length _ _
theorem arg_len : Len (arguments (L:=L)) (3*L.width+L.width+L.width) := by
  intro w
  simp only [arguments,List.length_append,enc_length,desc_length]

theorem key_wires {A : Bank (Pairs L)} (h : Wires A arguments) : Wires A key := by
  have hd : Len (fun w : Pairs L => L.desc w.1) (3*L.width) := fun _ => desc_length _ _
  have hx : Len (fun w : Pairs L => L.encode w.1 w.2.1) L.width := fun _ => enc_length _ _ _
  have hg : Len (fun w : Pairs L => L.generator w.1) L.width :=
    fun w => L.length _ _ _ (L.gen w.1)
  have hw : Wires A (join (join (fun w => L.desc w.1)
      (fun w => L.encode w.1 w.2.1)) (fun w => L.encode w.1 w.2.2)) := h
  have hp : Wires A (join (join key (fun w => L.generator w.1)) (fun w => L.tag w.1)) :=
    ((hw.split (hd.join hx)).1.split hd).1
  exact ((hp.split (key_len.join hg)).1.split key_len).1

def picked (N : L.Orders → Net) : List L.Orders → Block (Pairs L)
  | [] => key
  | o :: os => fun w => if key w = word L.width o.val then
      (N o).run (arguments w) else picked N os w

theorem picked_len (N : L.Orders → Net) (hl : ∀ o, (N o).outputs.length = L.width)
    (s : List L.Orders) : Len (picked N s) L.width := by
  induction s with
  | nil => exact key_len
  | cons o s ih =>
    intro w
    simp only [picked]
    split
    · exact (run_length _ _).trans (hl o)
    · exact ih w

theorem picked_ok (N : L.Orders → Net) (w : Pairs L) (s : List L.Orders)
    (h : index L w.1 ∈ s) :
    picked N s w = (N (index L w.1)).run (arguments w) := by
  induction s with
  | nil => simp at h
  | cons o s ih =>
    simp only [picked]
    split
    · rename_i he
      have hh : index L w.1 = o := by
        apply Subtype.ext
        exact (decode_word (L.fits _)).symm.trans
          ((congrArg decode he).trans (decode_word (L.order_properties o).2))
      rw [hh]
    · rename_i he
      apply ih
      exact (List.mem_cons.mp h).resolve_left (by rintro rfl; exact he rfl)

theorem picker (N : L.Orders → Net)
    (hn : ∀ o, (N o).ordinary) (ht : ∀ o, (N o).cost ≤ t)
    (hl : ∀ o, (N o).outputs.length = L.width)
    {A : Bank (Pairs L)} (h : Wires A arguments) (s : List L.Orders) :
    Build A (s.length*(t+(L.width*(0+12)+3+L.width*12))) (picked N s) := by
  induction s with
  | nil => exact (key_wires h).built
  | cons o s ih =>
    rw [List.length_cons,add_mul,one_mul,picked]
    apply ih.bind
    intro B hB hb
    obtain ⟨D,hD,hd⟩ := run_net B silence _ (hn o) (h.weaken hB) arg_len
    have hc := equal_fixed (O:=silence) (n:=0) (word L.width o.val) (word_length _ _)
      ((key_wires h).weaken (hB.trans hD.le)).ready key_len
    apply Build.then_do (hD.mono (ht o))
    simpa only [decide_eq_true_eq] using select_block hc hd (hb.weaken hD.le)
      (l:=L.width) (fun _ => (run_length _ _).trans (hl o)) (picked_len N hl s)

def selectCost (l t r : ℕ) := 3+3*(r*(t+(l*(0+12)+3+l*12))+l)

theorem merge (g : Pairs L → Prop)
    (h : ∀ o : L.Orders, ∃ E : Net, E.ordinary ∧ E.cost ≤ t ∧ E.outputs.length = L.width ∧
      ∀ w : Pairs L, index L w.1 = o → g w → E.run (arguments w) = product w) :
    ∃ E : Net, E.ordinary ∧ E.cost ≤ selectCost L.width t (Finset.univ.image L.p).card ∧
      ∀ w : Pairs L, g w → E.run (arguments w) = product w := by
  choose N hn ht hl hc using h
  let s := (Finset.univ : Finset L.Orders).toList
  have hs : s.length = (Finset.univ.image L.p).card := by simp [s,Level.Orders]
  obtain ⟨B,hB,hb⟩ := picker N hn ht hl (source_wires arg_len) s
  obtain ⟨E,hE,ht,_,he⟩ := finish arg_len (picked_len N hl s) hB hb
  rw [hs] at ht
  refine ⟨E,hE,ht,fun w hg => ?_⟩
  rw [he,picked_ok N w s (by simp [s])]
  exact hc _ w rfl hg

#print axioms merge
end CDHDLog.Circuits.Compiler
