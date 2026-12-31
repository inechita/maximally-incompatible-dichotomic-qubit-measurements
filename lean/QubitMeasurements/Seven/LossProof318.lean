import QubitMeasurements.Seven.LossTree318Part2

/-! The 6 complementary branches for 318. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem map318_0 :
    MapOK source318 core318 aux318 domain318 0 (select bank318 ![1,2,3,4,5,6,7,8,9,10,11,12,13])
      ![0,0,1,2,3,4,5,6,7,8] ![0,9,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch318_0 : Scarce source318 core318 aux318 domain318 0 :=
  use_cone map318_0 payable318 node318_18

theorem map318_2 :
    MapOK source318 core318 aux318 domain318 2 (select bank318 ![0,1,3,4,5,6,7,8,9,10,11,12,13])
      ![0,1,0,2,3,4,5,6,7,8] ![0,9,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch318_2 : Scarce source318 core318 aux318 domain318 2 :=
  use_cone map318_2 payable318 node318_37

theorem map318_5 :
    MapOK source318 core318 aux318 domain318 5 (select bank318 ![0,1,2,3,4,6,7,8,9,10,11,12,13])
      ![0,1,2,3,4,0,5,6,7,8] ![0,9,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch318_5 : Scarce source318 core318 aux318 domain318 5 :=
  use_cone map318_5 payable318 node318_52

theorem map318_6 :
    MapOK source318 core318 aux318 domain318 6 (select bank318 ![0,1,2,3,4,5,7,8,9,10,11,12,13])
      ![0,1,2,3,4,5,0,6,7,8] ![0,9,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch318_6 : Scarce source318 core318 aux318 domain318 6 :=
  use_cone map318_6 payable318 node318_71

theorem map318_7 :
    MapOK source318 core318 aux318 domain318 7 (select bank318 ![0,1,2,3,4,5,6,8,9,10,11,12,13])
      ![0,1,2,3,4,5,6,0,7,8] ![0,9,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch318_7 : Scarce source318 core318 aux318 domain318 7 :=
  use_cone map318_7 payable318 node318_90

theorem map318_9 :
    MapOK source318 core318 aux318 domain318 9 (select bank318 ![0,1,2,3,4,5,6,7,8,10,11,12,13])
      ![0,1,2,3,4,5,6,7,8,0] ![0,9,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch318_9 : Scarce source318 core318 aux318 domain318 9 :=
  use_cone map318_9 payable318 node318_103

theorem ready318 : Ready source318 domain318 := by
  refine solve body318 (by decide +kernel) (by decide +kernel) cover318 ?_
  intro i hi
  simp only [core318,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch318_0
  · exact branch318_2
  · exact branch318_5
  · exact branch318_6
  · exact branch318_7
  · exact branch318_9

end

end QubitSettings.Seven.Census.Thirteen.Loss
