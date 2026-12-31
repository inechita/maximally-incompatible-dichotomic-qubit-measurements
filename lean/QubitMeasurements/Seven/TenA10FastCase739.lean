import QubitMeasurements.Seven.TenA10FastTree739Part01

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem ready739 : Bounded source739 (Finset.univ : Finset (Fin 12)) := by
  refine transfer (C := {4,8}) (D := {5,7}) (by decide) (by decide)
    (by decide) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact face739A
  · exact face739B

theorem strict739 : Nine.Canonical (· < benchmark) 2886235062759 :=
  canonical reads739 ready739 key739 binding739

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
