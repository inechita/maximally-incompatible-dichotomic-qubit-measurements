import QubitMeasurements.Seven.TenA10MoreFace566A
import QubitMeasurements.Seven.TenA10MoreFace566B

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10More

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem next566 : Ready source566 ((Finset.univ : Finset (Fin 14)).erase 0) := by
  refine Thirteen.Loss.exchange (C := {9,6}) (D := {5,10}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact Thirteen.Loss.weaken ready566A (by decide +kernel)
  · exact ready566B

theorem ready566 : Ready source566 Finset.univ := by
  refine Thirteen.Loss.exchange (C := {9,0}) (D := {1,8}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ready566A
  · exact next566

theorem strict566 : Nine.Canonical (· < benchmark) 1103820229299 :=
  Weighted.marked_canonical signs566 body566 ready566 key566 binding566

end

end QubitSettings.Seven.Census.Deletion.Ten.A10More
