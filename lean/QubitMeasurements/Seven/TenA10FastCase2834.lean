import QubitMeasurements.Seven.TenA10FastTree2834Part03

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem ready2834 : Bounded source2834 (Finset.univ : Finset (Fin 12)) := by
  refine transfer (C := {4,8}) (D := {3,9}) (by decide) (by decide)
    (by decide) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact face2834B
  · exact face2834A

theorem strict2834 : Nine.Canonical (· < benchmark) 613616222390714389 :=
  canonical reads2834 ready2834 key2834 binding2834

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
