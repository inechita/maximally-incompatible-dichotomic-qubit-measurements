import QubitMeasurements.Seven.TenA10Face679A
import QubitMeasurements.Seven.TenA10Face679B

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem ready679 : Ready source679 Finset.univ := by
  refine Thirteen.Loss.exchange (C := {4,8}) (D := {6,7}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ready679A
  · exact ready679B

theorem strict679 : Nine.Canonical (· < benchmark) 2207634424295 :=
  Weighted.marked_canonical signs679 body679 ready679 key679 binding679

end

end QubitSettings.Seven.Census.Deletion.Ten.A10
