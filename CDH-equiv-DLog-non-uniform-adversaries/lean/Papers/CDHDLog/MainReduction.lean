import ScheduledRecovery
import Abundance

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
Theorem 1. The analytic input now follows from the RH antecedent. The
remaining arguments are the order-realization theorem in Cantor coordinates
and a finite public schedule for the checked hidden subroutines.
-/
noncomputable section
namespace CDHDLog

theorem advice_of_lpp (rh : RiemannHypothesis) (lpp : LPP) :
    ∃ b, 0 < b ∧ AdviceModels b :=
  advice_models rh proposition2 lpp character_estimates

theorem theorem1_of_implementation (lpp : LPP) (impl : ImplementsRecovery) : Theorem1 :=
  theorem1_from_inputs proposition2 lpp impl

theorem theorem1_of_schedule (lpp : LPP) (sched : SchedulesRecovery) : Theorem1 :=
  theorem1_of_implementation lpp (implements_of_schedule sched)

#print axioms advice_of_lpp
#print axioms theorem1_of_schedule
end CDHDLog
