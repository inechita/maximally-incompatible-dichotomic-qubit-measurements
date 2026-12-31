import QubitMeasurements.Seven.LossTree611BPart0

/-! The 6 complementary branches for 611B. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem map611B_0 :
    MapOK source611 core611B aux611B domain611B 0 (select bank611B ![1,2,3,5,6,7,9,10,11,12,13])
      ![0,0,1,2,0,3,4,5,0,6,7] ![0,8,9,0,0,0,0,0,0,10,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611B_0 : Scarce source611 core611B aux611B domain611B 0 :=
  use_cone map611B_0 payable611B node611B_2

theorem map611B_3 :
    MapOK source611 core611B aux611B domain611B 3 (select bank611B ![0,1,2,5,6,7,9,10,11,12,13])
      ![0,1,2,0,0,3,4,5,0,6,7] ![0,8,9,0,0,0,0,0,0,10,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611B_3 : Scarce source611 core611B aux611B domain611B 3 :=
  use_cone map611B_3 payable611B node611B_5

theorem map611B_5 :
    MapOK source611 core611B aux611B domain611B 5 (select bank611B ![0,1,2,3,6,7,9,10,11,12,13])
      ![0,1,2,3,0,0,4,5,0,6,7] ![0,8,9,0,0,0,0,0,0,10,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611B_5 : Scarce source611 core611B aux611B domain611B 5 :=
  use_cone map611B_5 payable611B node611B_12

theorem map611B_6 :
    MapOK source611 core611B aux611B domain611B 6 (select bank611B ![0,1,2,3,5,7,9,10,11,12,13])
      ![0,1,2,3,0,4,0,5,0,6,7] ![0,8,9,0,0,0,0,0,0,10,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611B_6 : Scarce source611 core611B aux611B domain611B 6 :=
  use_cone map611B_6 payable611B node611B_19

theorem map611B_7 :
    MapOK source611 core611B aux611B domain611B 7 (select bank611B ![0,1,2,3,5,6,9,10,11,12,13])
      ![0,1,2,3,0,4,5,0,0,6,7] ![0,8,9,0,0,0,0,0,0,10,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611B_7 : Scarce source611 core611B aux611B domain611B 7 :=
  use_cone map611B_7 payable611B node611B_26

theorem map611B_10 :
    MapOK source611 core611B aux611B domain611B 10 (select bank611B ![0,1,2,3,5,6,7,9,11,12,13])
      ![0,1,2,3,0,4,5,6,0,7,0] ![0,8,9,0,0,0,0,0,0,10,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch611B_10 : Scarce source611 core611B aux611B domain611B 10 :=
  use_cone map611B_10 payable611B node611B_31

theorem ready611B : Ready source611 domain611B := by
  refine solve body611 (by decide +kernel) (by decide +kernel) cover611B ?_
  intro i hi
  simp only [core611B,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch611B_0
  · exact branch611B_3
  · exact branch611B_5
  · exact branch611B_6
  · exact branch611B_7
  · exact branch611B_10

end

end QubitSettings.Seven.Census.Thirteen.Loss
