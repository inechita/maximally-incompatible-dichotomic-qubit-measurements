import QubitMeasurements.Seven.TenA10Face3536A
import QubitMeasurements.Seven.TenA10Face3536B

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem ready3536 : Ready source3536 Finset.univ := by
  refine Thirteen.Loss.exchange (C := {4,7}) (D := {3,8}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ready3536A
  · exact ready3536B

theorem strict3536 : Nine.Canonical (· < benchmark) 4674736413213738067 :=
  Weighted.marked_canonical signs3536 body3536 ready3536 key3536 binding3536

end

end QubitSettings.Seven.Census.Deletion.Ten.A10
