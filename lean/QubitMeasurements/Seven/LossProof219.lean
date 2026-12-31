import QubitMeasurements.Seven.LossTree219Part1

/-! The 6 complementary branches for 219. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem map219_0 :
    MapOK source219 core219 aux219 domain219 0 (select bank219 ![1,2,3,4,5,6,7,8,9,10,11,12])
      ![0,0,1,2,3,4,5,6,7,8] ![0,9,10,0,11,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch219_0 : Scarce source219 core219 aux219 domain219 0 :=
  use_cone map219_0 payable219 node219_10

theorem map219_3 :
    MapOK source219 core219 aux219 domain219 3 (select bank219 ![0,1,2,4,5,6,7,8,9,10,11,12])
      ![0,1,2,0,3,4,5,6,7,8] ![0,9,10,0,11,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch219_3 : Scarce source219 core219 aux219 domain219 3 :=
  use_cone map219_3 payable219 node219_21

theorem map219_5 :
    MapOK source219 core219 aux219 domain219 5 (select bank219 ![0,1,2,3,4,6,7,8,9,10,11,12])
      ![0,1,2,3,4,0,5,6,7,8] ![0,9,10,0,11,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch219_5 : Scarce source219 core219 aux219 domain219 5 :=
  use_cone map219_5 payable219 node219_32

theorem map219_6 :
    MapOK source219 core219 aux219 domain219 6 (select bank219 ![0,1,2,3,4,5,7,8,9,10,11,12])
      ![0,1,2,3,4,5,0,6,7,8] ![0,9,10,0,11,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch219_6 : Scarce source219 core219 aux219 domain219 6 :=
  use_cone map219_6 payable219 node219_39

theorem map219_7 :
    MapOK source219 core219 aux219 domain219 7 (select bank219 ![0,1,2,3,4,5,6,8,9,10,11,12])
      ![0,1,2,3,4,5,6,0,7,8] ![0,9,10,0,11,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch219_7 : Scarce source219 core219 aux219 domain219 7 :=
  use_cone map219_7 payable219 node219_50

theorem map219_8 :
    MapOK source219 core219 aux219 domain219 8 (select bank219 ![0,1,2,3,4,5,6,7,9,10,11,12])
      ![0,1,2,3,4,5,6,7,0,8] ![0,9,10,0,11,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch219_8 : Scarce source219 core219 aux219 domain219 8 :=
  use_cone map219_8 payable219 node219_61

theorem ready219 : Ready source219 domain219 := by
  refine solve body219 (by decide +kernel) (by decide +kernel) cover219 ?_
  intro i hi
  simp only [core219,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch219_0
  · exact branch219_3
  · exact branch219_5
  · exact branch219_6
  · exact branch219_7
  · exact branch219_8

end

end QubitSettings.Seven.Census.Thirteen.Loss
