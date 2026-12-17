import WireScalar

/-! Corollary 8, p. 9. The reverse circuit uses exactly one oracle
gate followed by an ordinary exponentiation circuit. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler.Power
open Machine
open scoped Classical
variable {L : Level} {op : Ops}

theorem independent (N : Net) (h : N.ordinary) (q : Bits → Bits) (s : Bits) :
    N.eval q s = N.run s := by
  have he (gs : List Gate) (hs : ∀ xs n, Gate.ask xs n ∉ gs) (t : Bits) :
      gs.foldl (Gate.step q) t = gs.foldl (Gate.step (fun _ => [])) t := by
    induction gs generalizing t with
    | nil => rfl
    | cons g gs ih =>
      cases g with
      | ask xs n => exact (hs xs n (by simp)).elim
      | nand i j => exact ih (fun xs n hg => hs xs n (List.mem_cons_of_mem _ hg)) _
  unfold Net.run Net.eval
  rw [he N.gates h]

def logWord (r : Inputs L) := L.residue r.d r.a
def input (r : Inputs L) := r.raw ++ logWord r

theorem len : Len (@input L) (5*L.width+L.width) := by
  have h : Len (@Request.raw L .reverse) (5*L.width) := (Request.input L .reverse).length
  exact h.join (m:=L.width) (v:=logWord) (fun _ => word_length _ _)

def remaining (c w : ℕ) := 3+3*(budget c w w + w)

theorem power_net (ho : Correct L op) :
    ∃ C : Net, C.ordinary ∧ C.cost ≤ remaining op.cost L.width ∧
      ∀ r : Inputs L, L.repr r.d (r.a*r.b) (C.run (input r)) := by
  let A := source (@input L) len
  have hl : Len (@Request.raw L .reverse) (5*L.width) := (Request.input L .reverse).length
  have h := Wires.split (u:=@Request.raw L .reverse) (v:=logWord) (source_wires len) hl
  have ha : Request.input L .reverse ≤ A := by
    rintro _ ⟨i,rfl⟩
    exact h.1 i
  have hx : Good (@Request.b L .reverse) Request.y := fun r => r.hy
  obtain ⟨B,z,hB,hz,hg⟩ := scalar ho (Request.parts.1.weaken ha)
    ((Request.parts.2.2 rfl).weaken ha) hx h.2 (k:=L.width) (fun _ => word_length _ _)
  obtain ⟨C,hC,hc,_,he⟩ := finish len hg.len hB hz
  refine ⟨C,hC,hc,?_⟩
  intro r
  have : NeZero (L.p r.d) := ⟨(L.prime r.d).ne_zero⟩
  rw [he r]
  simpa only [logWord,Level.residue,decode_word (r.a.val_lt.trans (L.fits _)),
    ZMod.natCast_zmod_val] using hg r

def Single (N : Net) := ∃ (idx : List ℕ) (w : ℕ) (C : Net), C.ordinary ∧
    N = ⟨Gate.ask idx w :: C.gates,C.outputs⟩

theorem single_net (ho : Correct L op) :
    ∃ N : Net, N.cost ≤ 1+L.width+L.width+remaining op.cost L.width ∧ Single N ∧
      ∀ r : Inputs L, L.repr r.d (r.a*r.b) (N.eval r.q r.raw) := by
  obtain ⟨C,hC,hc,he⟩ := power_net ho
  obtain ⟨idx,hidx,hs⟩ := (Request.parts (L:=L) (dir:=.reverse)).2.1.select
    (k:=L.width) (fun r => L.length _ _ _ r.hx)
  refine ⟨⟨Gate.ask idx L.width::C.gates,C.outputs⟩,?_,⟨_,_,C,hC,rfl⟩,?_⟩
  · simp only [Net.cost,List.map_cons,List.sum_cons,Gate.cost,hidx,add_assoc]
    unfold Net.cost at hc
    omega
  intro r
  have hh : Gate.step r.q r.raw (Gate.ask idx L.width) = input r := by
    have e : selectBits r.raw idx = r.x := hs r
    have hr := (show dlog L r.d r.q from r.valid) _ _ r.hx
    simp only [Gate.step,e,hr,input,logWord]
    rw [show selectBits (L.residue r.d r.a) (List.range L.width) = _ from
      take_exact (word_length L.width r.a.val)]
  change L.repr _ _ (C.eval r.q (Gate.step r.q r.raw (Gate.ask idx L.width)))
  rw [hh,independent C hC]
  exact he r

theorem one_query {F : Levels} (hf : Efficient F) :
    ∃ C : Family, small C ∧ (∀ n, Single (C n)) ∧ ∀ n, let L := F n
      ∀ d O, dlog L d O → ∀ a b x y, L.repr d a x → L.repr d b y →
        L.repr d (a*b) ((C n).eval O (L.desc d ++ x ++ y)) := by
  obtain ⟨m,i,e,hm,hi,he,hok⟩ := hf.operations
  let op : ℕ → Ops := fun n => ⟨m n,i n,e n⟩
  have h (n : ℕ) : Correct (F n) (op n) := ⟨hm.2 n,hi.2 n,he.2 n,hok n⟩
  choose C hC hs hw using fun n => single_net (h n)
  have hc : poly (fun n => (op n).cost) := plus (plus hm.1 hi.1) he.1
  have w := hf.width
  have hb := plus (plus hc hc) (times w (plus (plus hc hc) (times w (fixed 12))))
  have hr := plus (fixed 3) (times (fixed 3) (plus hb w))
  refine ⟨C,smaller (plus (plus (plus (fixed 1) w) w) hr) hC,hs,?_⟩
  intro n L d O hv a b x y hx hy
  exact hw n ⟨d,O,a,b,x,y,hx,hy,hv⟩

#print axioms one_query
end CDHDLog.Circuits.Compiler.Power
