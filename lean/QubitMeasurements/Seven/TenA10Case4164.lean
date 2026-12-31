import QubitMeasurements.Seven.TenA10Face4164A
import QubitMeasurements.Seven.TenA10Face4164B

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem ready4164 : Ready source4164 Finset.univ := by
  refine Thirteen.Loss.exchange (C := {3,9}) (D := {5,8}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ready4164A
  · exact ready4164B

theorem strict4164 : Nine.Canonical (· < benchmark) 13839703217031612507 :=
  Weighted.marked_canonical signs4164 body4164 ready4164 key4164 binding4164

end

end QubitSettings.Seven.Census.Deletion.Ten.A10
