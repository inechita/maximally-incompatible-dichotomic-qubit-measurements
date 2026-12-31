import QubitMeasurements.Seven.LossTree65Part2

/-! The 6 complementary branches for 65. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem map65_0 :
    MapOK source65 core65 aux65 domain65 0 (select bank65 ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])
      ![0,0,1,2,3,4,5,6,7,8,9] ![0,10,11,0,12,0,13,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch65_0 : Scarce source65 core65 aux65 domain65 0 :=
  use_cone map65_0 payable65 node65_20

theorem map65_3 :
    MapOK source65 core65 aux65 domain65 3 (select bank65 ![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15])
      ![0,1,2,0,3,4,5,6,7,8,9] ![0,10,11,0,12,0,13,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch65_3 : Scarce source65 core65 aux65 domain65 3 :=
  use_cone map65_3 payable65 node65_33

theorem map65_5 :
    MapOK source65 core65 aux65 domain65 5 (select bank65 ![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15])
      ![0,1,2,3,4,0,5,6,7,8,9] ![0,10,11,0,12,0,13,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch65_5 : Scarce source65 core65 aux65 domain65 5 :=
  use_cone map65_5 payable65 node65_44

theorem map65_7 :
    MapOK source65 core65 aux65 domain65 7 (select bank65 ![0,1,2,3,4,5,6,8,9,10,11,12,13,14,15])
      ![0,1,2,3,4,5,6,0,7,8,9] ![0,10,11,0,12,0,13,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch65_7 : Scarce source65 core65 aux65 domain65 7 :=
  use_cone map65_7 payable65 node65_57

theorem map65_8 :
    MapOK source65 core65 aux65 domain65 8 (select bank65 ![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15])
      ![0,1,2,3,4,5,6,7,0,8,9] ![0,10,11,0,12,0,13,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch65_8 : Scarce source65 core65 aux65 domain65 8 :=
  use_cone map65_8 payable65 node65_74

theorem map65_9 :
    MapOK source65 core65 aux65 domain65 9 (select bank65 ![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15])
      ![0,1,2,3,4,5,6,7,8,0,9] ![0,10,11,0,12,0,13,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch65_9 : Scarce source65 core65 aux65 domain65 9 :=
  use_cone map65_9 payable65 node65_85

theorem ready65 : Ready source65 domain65 := by
  refine solve body65 (by decide +kernel) (by decide +kernel) cover65 ?_
  intro i hi
  simp only [core65,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch65_0
  · exact branch65_3
  · exact branch65_5
  · exact branch65_7
  · exact branch65_8
  · exact branch65_9

end

end QubitSettings.Seven.Census.Thirteen.Loss
