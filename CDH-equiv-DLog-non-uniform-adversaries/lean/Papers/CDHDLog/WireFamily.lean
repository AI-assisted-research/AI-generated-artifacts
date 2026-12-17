import WireCompile

/-! Polynomial bounds and the exact simulation obligations in Bridge.
The number of description bits and distinct orders is polynomial.
Reading the first boundedly many bits of an advice word automatically
gives a stronger statement allowing arbitrary advice lengths. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open Machine
open scoped Classical
variable {f g : ℕ → ℕ} {F : Levels}

theorem smaller (h : poly f) (he : ∀ n, g n ≤ f n) : poly g := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun n => (he n).trans (hp n)⟩

theorem fixed (a : ℕ) : poly (fun _ => a) :=
  ⟨Polynomial.C a,fun _ => by simp⟩

theorem plus (h : poly f) (h' : poly g) : poly (fun n => f n + g n) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p+q,fun n => by rw [Polynomial.eval_add]; exact Nat.add_le_add (hp n) (hq n)⟩

theorem times (h : poly f) (h' : poly g) : poly (fun n => f n * g n) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p*q,fun n => by rw [Polynomial.eval_mul]; exact Nat.mul_le_mul (hp n) (hq n)⟩

theorem size {c k w t : ℕ → ℕ} (p : ℕ) (hc : poly c) (hk : poly k)
    (hw : poly w) (ht : poly t) : poly (fun n => cost (c n) p (k n) (w n) (t n)) := by
  have hd := plus (plus hw (fixed 1)) (times (fixed 2) ht)
  have hh := times hd hw
  have hp := plus (fixed p) (plus (times (fixed 4) (times hd (fixed 2))) (plus hh hh))
  have hs := plus (plus (plus (times (fixed 2) hc)
    (times hw (plus (plus (plus (fixed 1) hw) hw) (fixed 18)))) (times (fixed 10) hw)) (fixed 99)
  have hprice := plus (times (fixed p) (plus hs (fixed 12))) hs
  have horder := plus (times hk (plus (times hw (fixed 12)) (fixed 21))) (fixed 3)
  exact plus (plus (times hp horder) (times ht (times hp hprice))) hw

theorem compile_family (hf : Efficient F) (dir : Direction) (code : Program)
    (σ : ℕ → Bits) (B : Polynomial ℕ) :
    ∃ C : Family, small C ∧ ∀ n, Compiled (F n) dir code σ (B.eval n) (C n) := by
  obtain ⟨m,i,e,hm,hi,he,hok⟩ := hf.operations
  let op : ℕ → Ops := fun n => ⟨m n,i n,e n⟩
  have h (n : ℕ) : Correct (F n) (op n) := ⟨hm.2 n,hi.2 n,he.2 n,hok n⟩
  choose C hC hsim using fun n => compile_one (h n) dir code σ (B.eval n)
  have hp : poly (fun n => (op n).cost) := plus (plus hm.1 hi.1) he.1
  have ht : poly B.eval := ⟨B,fun _ => le_rfl⟩
  exact ⟨C,smaller (size code.length hp hf.orders hf.width ht) hC,hsim⟩

theorem compiles (F : Levels) (h : Efficient F) : Compiles F := by
  constructor
  · intro code B σ _
    obtain ⟨C,hC,e⟩ := compile_family h .forward code σ B
    refine ⟨C,hC,?_⟩
    intro n L d O hv a x hx P t ht s hr hh
    exact e n ⟨d,O,a,a,x,x,hx,hx,hv⟩ t ht s hr hh
  · intro code B
    obtain ⟨C,hC,e⟩ := compile_family h .reverse code (fun _ => []) B
    refine ⟨C,hC,?_⟩
    intro n L d O hv a b x y hx hy P t ht s hr hh z hz
    exact e n ⟨d,O,a,b,x,y,hx,hy,hv⟩ t ht s hr hh z hz

end CDHDLog.Circuits.Compiler

namespace CDHDLog.Circuits
theorem corollary8 : Corollary8 := corollary8_of_compilation Compiler.compiles

#print axioms Compiler.compiles
#print axioms corollary8
end CDHDLog.Circuits
