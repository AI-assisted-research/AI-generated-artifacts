import SchedulerSound

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Compositional finite source fragments. A fragment may be placed
inside an arbitrary surrounding schedule. Its source width never depends on
entry or exit addresses. The semantics charges useful work and control flow.
-/
noncomputable section
namespace CDHDLog.Machine.Public

structure Fragment where
  width : ℕ
  emit : ℕ → ℕ → Schedule
  sized : ∀ i j, (emit i j).length = width

def Slice (s : Schedule) (i : ℕ) (u : Schedule) := ∃ v, s.drop i = u ++ v

variable {s u v : Schedule} {i j : ℕ}

theorem Slice.head {c : Command} (h : Slice s i (c :: u)) : s[i]? = some c := by
  obtain ⟨tail,ht⟩ := h
  simpa using congrArg List.head? ht

theorem Slice.tail {c : Command} (h : Slice s i (c :: u)) : Slice s (i+1) u := by
  obtain ⟨tail,ht⟩ := h
  refine ⟨tail,?_⟩
  rw [← List.drop_drop, ht]
  rfl

theorem Slice.left (h : Slice s i (u ++ v)) : Slice s i u := by
  obtain ⟨tail,ht⟩ := h
  exact ⟨v ++ tail, by rw [ht, List.append_assoc]⟩

theorem Slice.right (h : Slice s i (u ++ v)) : Slice s (i+u.length) v := by
  obtain ⟨tail,ht⟩ := h
  exact ⟨tail, by rw [← List.drop_drop, ht, List.append_assoc, List.drop_left]⟩

def Fragment.seq (a b : Fragment) : Fragment where
  width := a.width+b.width
  emit i j := a.emit i (i+a.width) ++ b.emit (i+a.width) j
  sized i j := by rw [List.length_append,a.sized,b.sized]

def Fragment.close (a : Fragment) : Schedule := a.emit 0 a.width ++ [.halt]

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)

def Effect (a : Fragment) (x y : Frame P.G) (t d : ℕ) :=
  ∀ (s : Schedule) (i j : ℕ), Slice s i (a.emit i j) →
    ∀ out t' d', Exec P s out j y t' d' → Exec P s out i x (t+t') (d+d')

variable {P} {a b : Fragment} {x y z : Frame P.G} {t d t' d' : ℕ}

theorem Effect.seq (h : Effect P a x y t d) (k : Effect P b y z t' d') :
    Effect P (a.seq b) x z (t+t') (d+d') := by
  intro s i j hs out T D he
  rw [add_assoc,add_assoc d]
  have hr := hs.right
  rw [a.sized] at hr
  exact h s _ _ hs.left out _ _ (k s _ _ hr out T D he)

theorem Effect.mono (h : Effect P a x y t d) (ht : t ≤ t') (hd : d ≤ d') :
    Effect P a x y t' d' := by
  intro s i j hs out T D he
  exact (h s i j hs out T D he).weaken (Nat.add_le_add_right ht T) (Nat.add_le_add_right hd D)

theorem Effect.close (h : Effect P a x y t d) :
    Exec P a.close (y.bits 3) 0 x t d := by
  have hh : a.close[a.width]? = some .halt := by
    rw [Fragment.close,List.getElem?_append_right (by rw [a.sized]),a.sized,Nat.sub_self]
    rfl
  exact h _ 0 a.width ⟨[.halt],rfl⟩ _ 0 0 (.halt hh rfl)

/-- End-to-end semantics on actual oracle-machine states. -/
theorem Effect.machine (h : Effect P a x y t d) :
    Runs P a.close (y.bits 3) (x.atPc 0 0) t d := h.close.sound 0

#print axioms Effect.machine
end CDHDLog.Machine.Public
