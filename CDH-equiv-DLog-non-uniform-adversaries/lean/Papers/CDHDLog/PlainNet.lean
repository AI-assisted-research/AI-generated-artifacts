import WireBits

/-! Any network evaluated with the empty oracle can be made ordinary on
a fixed input length. Insert a true wire after the inputs, simulate each
empty-oracle output by a NAND of that wire with itself and shift indices. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
namespace Erase

def blank : Bits → Bits := fun _ => []

def shift (m i : ℕ) := if i < m then i else i+1

def insert (s t : Bits) := s ++ (true::t)

theorem read_shift (s t : Bits) (i : ℕ) :
    (insert s t)[shift s.length i]? = (s++t)[i]? := by
  unfold insert shift
  split
  · rw [List.getElem?_append_left (by assumption),List.getElem?_append_left (by assumption)]
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      show i+1-s.length = i-s.length+1 by omega,List.getElem?_cons_succ]

def gates (m : ℕ) : Gate → List Gate
  | .nand i j => [.nand (shift m i) (shift m j)]
  | .ask _ n => List.replicate n (.nand m m)

theorem blanks (s t : Bits) (n : ℕ) :
    (List.replicate n (Gate.nand s.length s.length)).foldl (Gate.step blank) (insert s t) =
      insert s (t++List.replicate n false) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    have he : Gate.step blank (insert s t) (.nand s.length s.length) =
        insert s (t++[false]) := by simp [Gate.step,insert,List.append_assoc]
    rw [he,ih,List.replicate_succ,List.append_assoc]
    rfl

theorem single (s t : Bits) (g : Gate) :
    ∃ u, Gate.step blank (s++t) g = s++u ∧
      (gates s.length g).foldl (Gate.step blank) (insert s t) = insert s u := by
  cases g with
  | nand i j =>
    refine ⟨t++[!((s++t)[i]?.getD false && (s++t)[j]?.getD false)],by simp [Gate.step],?_⟩
    simp only [gates,List.foldl_cons,List.foldl_nil,Gate.step,read_shift]
    simp [insert]
  | ask xs n =>
    refine ⟨t++List.replicate n false,?_,blanks _ _ _⟩
    simp [Gate.step,blank,selectBits]

theorem simulation (s t : Bits) (gs : List Gate) :
    ∃ u, gs.foldl (Gate.step blank) (s++t) = s++u ∧
      (gs.flatMap (gates s.length)).foldl (Gate.step blank) (insert s t) = insert s u := by
  induction gs generalizing t with
  | nil => exact ⟨t,rfl,rfl⟩
  | cons g gs ih =>
    obtain ⟨t',h₁,h₂⟩ := single s t g
    obtain ⟨u,h₃,h₄⟩ := ih t'
    exact ⟨u,by rw [List.foldl_cons,h₁,h₃],
      by rw [List.flatMap_cons,List.foldl_append,h₂,h₄]⟩

def net (m : ℕ) (C : Net) : Net :=
  ⟨.nand m m::C.gates.flatMap (gates m),C.outputs.map (shift m)⟩

theorem ordinary (m : ℕ) (C : Net) : (net m C).ordinary := by
  intro xs n
  simp only [net,List.mem_cons,List.mem_flatMap]
  rintro (he|⟨g,_,hg⟩)
  · cases he
  cases g <;> simp [gates,List.mem_replicate] at hg

theorem evaluates (m : ℕ) (C : Net) (s : Bits) (hs : s.length = m) : (net m C).run s = C.run s := by
  subst m
  have he : Gate.step blank s (.nand s.length s.length) = insert s [] := by simp [Gate.step,insert]
  obtain ⟨u,h₁,h₂⟩ := simulation s [] C.gates
  rw [List.append_nil] at h₁
  change selectBits ((net s.length C).gates.foldl (Gate.step blank) s) _ =
    selectBits (C.gates.foldl (Gate.step blank) s) _
  simp only [net,List.foldl_cons,he,h₂,h₁,selectBits,List.map_map,Function.comp_def,read_shift]

theorem bound (m : ℕ) (C : Net) : (net m C).cost ≤ 3+3*C.cost := by
  have hh (g : Gate) : gatesCost (gates m g) ≤ 3*g.cost := by
    cases g <;> simp [gatesCost,gates,Gate.cost,List.map_replicate]
    omega
  have hl (gs : List Gate) : gatesCost (gs.flatMap (gates m)) ≤ 3*gatesCost gs := by
    induction gs with
    | nil => simp [gatesCost]
    | cons g gs ih =>
      have := hh g
      simp only [gatesCost,List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,
        List.sum_cons] at *
      omega
  have := hl C.gates
  simp only [Net.cost,net,gatesCost,List.map_cons,List.sum_cons,Gate.cost,List.length_map] at *
  omega

#print axioms evaluates
#print axioms bound
end Erase
end CDHDLog.Circuits.Compiler
