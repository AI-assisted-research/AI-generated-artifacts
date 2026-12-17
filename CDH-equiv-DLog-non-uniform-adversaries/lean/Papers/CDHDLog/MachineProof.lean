import MainReduction
import RunAll

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
Theorem 1. The machine is chosen before the prime, curve, advice, group
presentation and challenge. The only external lemma argument in
`theorem1_of_lpp` is the realization theorem in Cantor coordinates.
The Riemann hypothesis is part of the target `Theorem1`.
-/
noncomputable section
namespace CDHDLog
open Filter Machine Machine.Public Machine.Public.Explicit

theorem schedules_recovery : SchedulesRecovery := by
  intro b _
  refine ⟨runAll.close,fullClock,queryFactor,?_⟩
  filter_upwards [eventually_gt_atTop 2,eventually_outer] with p hp hP
  intro inst σ hs f J c hg hc P x
  exact runAll_ok P hp hP σ hs J hg hc x

theorem implements_recovery : ImplementsRecovery :=
  implements_of_schedule schedules_recovery

theorem theorem1_of_lpp (lpp : LPP) : Theorem1 :=
  theorem1_of_schedule lpp schedules_recovery

#print axioms schedules_recovery
#print axioms implements_recovery
#print axioms theorem1_of_lpp
end CDHDLog
