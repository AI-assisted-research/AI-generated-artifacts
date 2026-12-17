import OrderMachine
import CompareClass

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Emit a public candidate multiple for the residue scan and restore
the base frame for the next candidate. All operations are query-free.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Hidden

def readback : Fin 5 → Decision 14 :=
  ![.leaf (.var 9),.leaf (.var 10),.leaf (.var 11),.leaf (.var 12),.leaf (.var 13)]

def extract : Fin 19 → Decision 14 := Fin.append readback reset

variable {p : ℕ} [Fact p.Prime] (a : Fin 4 → ZMod p)
    (J : Jacobian (quintic a)) (x y : Reduced (quintic a))

theorem extract_eval :
    let := J.law
    frame (Bank.eval extract (pack a x y)) =
      (fields y).map word ++ frame (pack a x 0) := by
  let := J.law
  let e := pack a x y
  have he : List.ofFn (Bank.eval extract e) =
      fields y ++ List.ofFn (pack a x 0) := by
    have hh := congrArg (List.map (fun d => Decision.eval e d))
      (List.ofFn_fin_append readback reset)
    rw [List.map_append,List.map_ofFn,List.map_ofFn,List.map_ofFn] at hh
    change List.ofFn (Bank.eval extract e) = List.ofFn (Bank.eval readback e) ++
      List.ofFn (Bank.eval reset e) at hh
    have hr : List.ofFn (Bank.eval readback e) = fields y := by
      simp only [List.ofFn_succ,List.ofFn_zero]
      rfl
    rw [hr,show Bank.eval reset e = _ from reset_ok a J x y] at hh
    exact hh
  have hh := congrArg (List.map word) he
  rw [List.map_append,List.map_ofFn,List.map_ofFn] at hh
  dsimp only
  simp only [frame,env,List.nil_append]
  rw [← List.append_assoc]
  exact congrArg (fun l => l ++ [p.bits]) hh

def candidate := scalar.seq (transfer extract)

def candidateTime (p k : ℕ) := elapsed p k + transferCost extract * weight p

theorem candidate_ok (hp : 2 < p) (k : ℕ) (r : File) :
    let := J.law
    let B := frame (pack a x 0)
    BitEffect candidate (atRest (k.bits :: (B++r)))
      (atRest ((fields (k • x)).map word ++ (B++r))) (candidateTime p k) := by
  let := J.law
  have hh := transfer_update hp extract (pack a x (k • x)) r
  rw [extract_eval a J,List.append_assoc] at hh
  exact (scalar_ok hp a J x k r).seq hh

def withLive := (((across 6 15).seq candidate).seq (rotate 20 6)).seq (rotate 6 5)
def liveCost := 3 * perBit + transferCost extract + 30000

theorem withLive_ok (hp : 2 < p) (k : ℕ) (hk : k.bits.length ≤ 2*limit p)
    (u r : File) (hu : u.length = 6) (hl : load u ≤ 66*limit p) :
    let := J.law
    let B := frame (pack a x 0)
    BitEffect withLive (atRest (k.bits :: (u++(B++r))))
      (atRest ((fields (k • x)).map word ++ (u++(B++r)))) (liveCost*(limit p)^2) := by
  let := J.law
  let B := frame (pack a x 0)
  let v := (fields (k • x)).map word
  have hb : B.length = 15 := frame_size _
  have hv : v.length = 5 := by simp [v,fields]
  have h₁ := across_ok k.bits u B r
  rw [hu,hb] at h₁
  have h₂ := candidate_ok a J x hp k (u++r)
  have h₃ := rotate_ok (v++B) u r
  rw [List.length_append,hv,hb,hu,load_append,List.append_assoc,
    List.append_assoc] at h₃
  have h₄ := rotate_ok u v (B++r)
  rw [hu,hv] at h₄
  have he := ((h₁.seq h₂).seq h₃).seq h₄
  apply he.mono
  have hK := large p
  have hK' := (weight_pos p).trans hK
  have hB : load B ≤ 165*limit p :=
    (frame_load (pack a x 0)).trans (Nat.mul_le_mul_left _ hK)
  have hsmall : Small p v := by
    intro w hw
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
    exact word_bound _
  have hv' := hsmall.load_bound
  rw [hv] at hv'
  have ht : candidateTime p k ≤ (2*perBit+transferCost extract+1500)*(limit p)^2 := by
    have := Nat.mul_le_mul hk (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left (perBit+44*(14+1)+18) hK) (Nat.mul_le_mul_left 12 hk))
      (le_rfl : 2 ≤ 2))
    have := Nat.mul_le_mul_left (transferCost extract)
      (hK.trans (show limit p ≤ (limit p)^2 by nlinarith))
    unfold candidateTime elapsed
    nlinarith
  unfold liveCost
  nlinarith [Nat.zero_le (perBit*(limit p)^2)]

#print axioms withLive_ok
end CDHDLog.Machine.Public.Explicit
