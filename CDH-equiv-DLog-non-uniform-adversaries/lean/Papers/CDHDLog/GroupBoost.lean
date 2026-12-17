import GroupElection

/-! Compile Nonuniform.amplify for a fixed order and tape. The same
circuit works on all descriptions in this order bucket. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler.Reader
open GroupOps
variable {Ω : Type} {p n l m : ℕ} [Fact p.Prime] {A : Bank Ω} {x y : Ω → ZMod p}
    {G : GroupOps Ω p l n} (R : Reader G)

def candidates (x y : Ω → ZMod p) (t : List (Nonuniform.Seed (ZMod p))) :=
  t.map fun s w => Nonuniform.candidate (R.answer w) (x w,y w) s

theorem trials (ha : Wires A G.pub) (hx : Wires A (G.val x)) (hy : Wires A (G.val y))
    (t : List (Nonuniform.Seed (ZMod p))) :
    ∃ B, Extend silence A B (t.length*trialCost l n) ∧
      ∀ z ∈ R.candidates x y t, Wires B (G.val z) := by
  induction t with
  | nil => exact ⟨A,by simpa using Extend.refl A,by simp [candidates]⟩
  | cons s t ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨C,hC,hc⟩ := R.trial (ha.weaken hB.le) (hx.weaken hB.le) (hy.weaken hB.le) s
    refine ⟨C,by rw [List.length_cons,add_mul,one_mul]; exact hB.trans hC,?_⟩
    intro z hz
    rw [candidates,List.map_cons,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact hc
    exact (hb z hz).weaken hC.le

def work (l n m : ℕ) :=
  n+n+m*testCost l n+(m*trialCost l n+(n+n+m*(compareCost m n+l*12)))

theorem boost (ha : Wires A G.pub) (hx : Wires A (G.val x)) (hy : Wires A (G.val y))
    (k : ℕ) (hk : 2*k ≤ m) (t : List (Nonuniform.Seed (ZMod p))) (ht : t.length ≤ m) :
    Build A (work l n m)
      (G.val (fun w => Nonuniform.amplify k t (R.answer w) (x w,y w))) := by
  by_cases hp : p ≤ 2*k
  · simp only [Nonuniform.amplify,ZMod.card,hp,ite_true,Nonuniform.enumerate_eq,Nonuniform.target]
    apply (G.small_order ha hx hy).mono
    have := Nat.mul_le_mul_right (testCost l n) (hp.trans hk)
    unfold work
    omega
  · simp only [Nonuniform.amplify,ZMod.card,hp,ite_false]
    let s := R.candidates x y t
    have hs : s.length = t.length := List.length_map _
    have he : (fun w => Nonuniform.plurality
        (t.map (Nonuniform.candidate (R.answer w) (x w,y w)))) = leading s s := by
      funext w
      simp only [leading,s,candidates,List.map_map,Function.comp_def,Nonuniform.plurality]
    rw [he]
    obtain ⟨B,hB,hb⟩ := R.trials ha hx hy t
    apply (Build.then_do hB (G.elect (ha.weaken hB.le) s s hb hb (hs.le.trans ht))).mono
    have := Nat.mul_le_mul_right (trialCost l n) ht
    have := Nat.mul_le_mul_right (compareCost m n+l*12) ht
    rw [hs]
    unfold work
    omega

#print axioms boost
end CDHDLog.Circuits.Compiler.Reader
