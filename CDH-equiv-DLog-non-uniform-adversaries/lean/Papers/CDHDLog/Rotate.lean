import Reframe

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Change public register layouts around a subroutine while retaining
the current scalar at the top. Only the exchanged blocks affect cost.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def rotate : ℕ → ℕ → Fragment
  | 0,_ => pass 0
  | n+1,m => (bury (n+m)).seq (rotate n (m+1))

theorem rotate_ok (u v r : File) :
    BitEffect (rotate u.length v.length) (atRest (u++(v++r))) (atRest (v++(u++r)))
      (u.length * (2*(load u + load v)+9)+2) := by
  induction u generalizing v with
  | nil => simp only [List.nil_append,List.length_nil,zero_mul,zero_add]; exact pass_ok _ _
  | cons a u ih =>
    have h₁ := bury_ok (u++v) a r
    rw [List.length_append,List.append_assoc,List.append_assoc,load_append] at h₁
    have h₂ := ih (v++[a])
    rw [List.length_append,List.length_singleton,List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append,load_append,load,load] at h₂
    apply (h₁.seq h₂).mono
    rw [load,List.length_cons]
    nlinarith

def across (n m : ℕ) :=
  ((bury (n+m)).seq (rotate n (m+1))).seq (expose m)

theorem across_ok (a : Word) (u v r : File) :
    BitEffect (across u.length v.length) (atRest (a::(u++(v++r)))) (atRest (a::(v++(u++r))))
      ((u.length+2)*(2*(load u + load v + 6*a.length)+20)+2) := by
  have h₁ := bury_ok (u++v) a r
  rw [List.length_append,List.append_assoc,List.append_assoc,load_append] at h₁
  have h₂ := rotate_ok u (v++[a]) r
  rw [List.length_append,List.length_singleton,List.append_assoc,List.append_assoc,
    List.singleton_append,List.singleton_append,load_append,load,load] at h₂
  have h₃ := expose_ok v a (u++r)
  apply ((h₁.seq h₂).seq h₃).mono
  nlinarith

#print axioms across_ok
end CDHDLog.Machine.Public.Bits.Regs
