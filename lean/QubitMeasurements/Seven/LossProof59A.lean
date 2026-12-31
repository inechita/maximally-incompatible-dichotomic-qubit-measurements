import QubitMeasurements.Seven.LossTree59APart3

/-! The 6 complementary branches for 59A. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem map59A_0 :
    MapOK source59 core59A aux59A domain59A 0 (select bank59A ![2,3,4,5,6,7,8,9,10,11,12])
      ![0,0,0,1,2,3,4,5,6,7] ![0,0,8,0,0,0,0,9,0,10] 60 60 := by
  constructor <;> decide +kernel

theorem branch59A_0 : Scarce source59 core59A aux59A domain59A 0 :=
  use_cone map59A_0 payable59A node59A_118

theorem map59A_3 :
    MapOK source59 core59A aux59A domain59A 3 (select bank59A ![0,2,4,5,6,7,8,9,10,11,12])
      ![0,0,1,0,2,3,4,5,6,7] ![0,0,8,0,0,0,0,9,0,10] 60 60 := by
  constructor <;> decide +kernel

theorem branch59A_3 : Scarce source59 core59A aux59A domain59A 3 :=
  use_cone map59A_3 payable59A node59A_123

theorem map59A_4 :
    MapOK source59 core59A aux59A domain59A 4 (select bank59A ![0,2,3,5,6,7,8,9,10,11,12])
      ![0,0,1,2,0,3,4,5,6,7] ![0,0,8,0,0,0,0,9,0,10] 60 60 := by
  constructor <;> decide +kernel

theorem branch59A_4 : Scarce source59 core59A aux59A domain59A 4 :=
  use_cone map59A_4 payable59A node59A_128

theorem map59A_5 :
    MapOK source59 core59A aux59A domain59A 5 (select bank59A ![0,2,3,4,6,7,8,9,10,11,12])
      ![0,0,1,2,3,0,4,5,6,7] ![0,0,8,0,0,0,0,9,0,10] 60 60 := by
  constructor <;> decide +kernel

theorem branch59A_5 : Scarce source59 core59A aux59A domain59A 5 :=
  use_cone map59A_5 payable59A node59A_133

theorem map59A_6 :
    MapOK source59 core59A aux59A domain59A 6 (select bank59A ![0,2,3,4,5,7,8,9,10,11,12])
      ![0,0,1,2,3,4,0,5,6,7] ![0,0,8,0,0,0,0,9,0,10] 60 60 := by
  constructor <;> decide +kernel

theorem branch59A_6 : Scarce source59 core59A aux59A domain59A 6 :=
  use_cone map59A_6 payable59A node59A_138

theorem map59A_8 :
    MapOK source59 core59A aux59A domain59A 8 (select bank59A ![0,2,3,4,5,6,7,9,10,11,12])
      ![0,0,1,2,3,4,5,6,0,7] ![0,0,8,0,0,0,0,9,0,10] 60 60 := by
  constructor <;> decide +kernel

theorem branch59A_8 : Scarce source59 core59A aux59A domain59A 8 :=
  use_cone map59A_8 payable59A node59A_141

theorem ready59A : Ready source59 domain59A := by
  refine solve body59 (by decide +kernel) (by decide +kernel) cover59A ?_
  intro i hi
  simp only [core59A,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch59A_0
  · exact branch59A_3
  · exact branch59A_4
  · exact branch59A_5
  · exact branch59A_6
  · exact branch59A_8

end

end QubitSettings.Seven.Census.Thirteen.Loss
