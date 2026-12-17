import VoteWires

/-! The exact tie-breaking convention of Nonuniform.best and direct
enumeration for small primes. Both branches use public constants only. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler.GroupOps
open scoped Classical
variable {Ω : Type} {p n l m : ℕ} (G : GroupOps Ω p l n) {A : Bank Ω}
    {x y : Ω → ZMod p}

def leading (s t : List (Ω → ZMod p)) (w : Ω) :=
  Nonuniform.best (fun z => Nonuniform.votes z (s.map fun i => i w)) 0 (t.map fun i => i w)

theorem elect (ha : Wires A G.pub) (s t : List (Ω → ZMod p))
    (hs : ∀ z ∈ s, Wires A (G.val z)) (ht : ∀ z ∈ t, Wires A (G.val z))
    (hm : s.length ≤ m) :
    Build A (n+n+t.length*(compareCost m n+l*12)) (G.val (leading s t)) := by
  induction t with
  | nil =>
    simp only [List.length_nil,zero_mul,add_zero]
    exact G.zero ha
  | cons i t ih =>
    obtain ⟨B,hB,hb⟩ := ih (fun z hz => ht z (List.mem_cons_of_mem _ hz))
    have hc := G.more (ha.weaken hB.le) hb ((ht i (by simp)).weaken hB.le) s
      (fun z hz => (hs z hz).weaken hB.le) hm
    have hh := G.choose hc ((ht i (by simp)).weaken hB.le) hb
    have he : leading s (i::t) = fun w =>
        if decide (tally s (leading s t) w < tally s i w) then i w else leading s t w := by
      funext w
      by_cases h : tally s (leading s t) w < tally s i w
      · rw [decide_eq_true h,ite_eq_left rfl]
        simp only [leading,List.map_cons,Nonuniform.best]; exact ite_eq_left h
      · rw [decide_eq_false h,ite_eq_right (by decide : false ≠ true)]
        simp only [leading,List.map_cons,Nonuniform.best]; exact ite_eq_right h
    rw [he,List.length_cons,add_mul,one_mul,← add_assoc]
    exact Build.then_do hB hh

variable [Fact p.Prime]

def scan (x y : Ω → ZMod p) (s : List (ZMod p)) (w : Ω) :=
  if x w ∈ s then x w*y w else 0

def testCost (l n : ℕ) := scalarCost l n l + (scalarCost l n l + (n+l*12))

theorem scan_ok (ha : Wires A G.pub) (hx : Wires A (G.val x)) (hy : Wires A (G.val y))
    (s : List (ZMod p)) :
    Build A (n+n+s.length*testCost l n) (G.val (scan x y s)) := by
  induction s with
  | nil =>
    simp
    exact G.zero ha
  | cons c s ih =>
    rw [List.length_cons,add_mul,one_mul,← add_assoc]
    apply ih.bind
    intro B hB hb
    apply (G.literal (ha.weaken hB) c).bind
    intro C hC hc
    have hac := hB.trans hC
    apply (G.times (ha.weaken hac) (hy.weaken hac) c).bind
    intro D hD hd
    have had := hac.trans hD
    have ht := G.eq D (ha.weaken had) x (fun _ => c) (hx.weaken had) (hc.weaken hD)
    have he : scan x y (c::s) = fun w =>
        if decide (x w = c) then c*y w else scan x y s w := by
      funext w
      by_cases h : x w = c <;> simp [scan,h]
    rw [he]
    exact G.choose ht hd (hb.weaken (hC.trans hD))

theorem small_order (ha : Wires A G.pub) (hx : Wires A (G.val x)) (hy : Wires A (G.val y)) :
    Build A (n+n+p*testCost l n) (G.val (fun w => x w*y w)) := by
  have hh := G.scan_ok ha hx hy Finset.univ.toList
  have he : scan x y Finset.univ.toList = fun w => x w*y w := by funext w; simp [scan]
  simpa [he,ZMod.card] using hh

#print axioms elect
#print axioms small_order
end CDHDLog.Circuits.Compiler.GroupOps
