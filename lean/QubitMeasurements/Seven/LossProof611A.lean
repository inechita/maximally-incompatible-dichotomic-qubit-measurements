import QubitMeasurements.Seven.LossTree611APart1

/-! The 6 complementary branches for 611A. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem map611A_0 :
    MapOK source611 core611A aux611A domain611A 0 (select bank611A ![2,3,4,5,6,7,8,9,10,11,12,13,14])
      ![0,0,0,1,2,3,4,5,6,7,8] ![0,0,9,0,10,0,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611A_0 : Scarce source611 core611A aux611A domain611A 0 :=
  use_cone map611A_0 payable611A node611A_2

theorem map611A_3 :
    MapOK source611 core611A aux611A domain611A 3 (select bank611A ![0,2,4,5,6,7,8,9,10,11,12,13,14])
      ![0,0,1,0,2,3,4,5,6,7,8] ![0,0,9,0,10,0,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611A_3 : Scarce source611 core611A aux611A domain611A 3 :=
  use_cone map611A_3 payable611A node611A_5

theorem map611A_5 :
    MapOK source611 core611A aux611A domain611A 5 (select bank611A ![0,2,3,4,6,7,8,9,10,11,12,13,14])
      ![0,0,1,2,3,0,4,5,6,7,8] ![0,0,9,0,10,0,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611A_5 : Scarce source611 core611A aux611A domain611A 5 :=
  use_cone map611A_5 payable611A node611A_12

theorem map611A_6 :
    MapOK source611 core611A aux611A domain611A 6 (select bank611A ![0,2,3,4,5,7,8,9,10,11,12,13,14])
      ![0,0,1,2,3,4,0,5,6,7,8] ![0,0,9,0,10,0,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611A_6 : Scarce source611 core611A aux611A domain611A 6 :=
  use_cone map611A_6 payable611A node611A_19

theorem map611A_7 :
    MapOK source611 core611A aux611A domain611A 7 (select bank611A ![0,2,3,4,5,6,8,9,10,11,12,13,14])
      ![0,0,1,2,3,4,5,0,6,7,8] ![0,0,9,0,10,0,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611A_7 : Scarce source611 core611A aux611A domain611A 7 :=
  use_cone map611A_7 payable611A node611A_26

theorem map611A_10 :
    MapOK source611 core611A aux611A domain611A 10 (select bank611A ![0,2,3,4,5,6,7,8,9,11,12,13,14])
      ![0,0,1,2,3,4,5,6,7,8,0] ![0,0,9,0,10,0,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611A_10 : Scarce source611 core611A aux611A domain611A 10 :=
  use_cone map611A_10 payable611A node611A_33

theorem ready611A : Ready source611 domain611A := by
  refine solve body611 (by decide +kernel) (by decide +kernel) cover611A ?_
  intro i hi
  simp only [core611A,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch611A_0
  · exact branch611A_3
  · exact branch611A_5
  · exact branch611A_6
  · exact branch611A_7
  · exact branch611A_10

end

end QubitSettings.Seven.Census.Thirteen.Loss
