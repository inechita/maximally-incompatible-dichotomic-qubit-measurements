import QubitMeasurements.Seven.TenA10MoreFace1080A
import QubitMeasurements.Seven.TenA10MoreFace1080B

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10More

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem next1080 : Ready source1080 ((Finset.univ : Finset (Fin 14)).erase 7) := by
  refine Thirteen.Loss.exchange (C := {3,10}) (D := {2,11}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact Thirteen.Loss.weaken ready1080A (by decide +kernel)
  · exact ready1080B

theorem ready1080 : Ready source1080 Finset.univ := by
  refine Thirteen.Loss.exchange (C := {3,7}) (D := {5,6}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ready1080A
  · exact next1080

theorem strict1080 : Nine.Canonical (· < benchmark) 87960930694435 :=
  Weighted.marked_canonical signs1080 body1080 ready1080 key1080 binding1080

end

end QubitSettings.Seven.Census.Deletion.Ten.A10More
