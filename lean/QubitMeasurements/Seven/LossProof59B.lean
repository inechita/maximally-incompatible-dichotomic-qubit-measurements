import QubitMeasurements.Seven.LossTree59BPart3

/-! The 6 complementary branches for 59B. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem map59B_0 :
    MapOK source59 core59B aux59B domain59B 0 (select bank59B ![1,2,3,4,5,6,7,8,10,11,12])
      ![0,0,1,2,3,4,5,6,7,0] ![0,8,9,0,0,0,0,10,0,0] 3600 600 := by
  constructor <;> decide +kernel

theorem branch59B_0 : Scarce source59 core59B aux59B domain59B 0 :=
  use_cone map59B_0 payable59B node59B_104

theorem map59B_3 :
    MapOK source59 core59B aux59B domain59B 3 (select bank59B ![0,1,2,4,5,6,7,8,10,11,12])
      ![0,1,2,0,3,4,5,6,7,0] ![0,8,9,0,0,0,0,10,0,0] 3600 600 := by
  constructor <;> decide +kernel

theorem branch59B_3 : Scarce source59 core59B aux59B domain59B 3 :=
  use_cone map59B_3 payable59B node59B_109

theorem map59B_4 :
    MapOK source59 core59B aux59B domain59B 4 (select bank59B ![0,1,2,3,5,6,7,8,10,11,12])
      ![0,1,2,3,0,4,5,6,7,0] ![0,8,9,0,0,0,0,10,0,0] 3600 600 := by
  constructor <;> decide +kernel

theorem branch59B_4 : Scarce source59 core59B aux59B domain59B 4 :=
  use_cone map59B_4 payable59B node59B_118

theorem map59B_5 :
    MapOK source59 core59B aux59B domain59B 5 (select bank59B ![0,1,2,3,4,6,7,8,10,11,12])
      ![0,1,2,3,4,0,5,6,7,0] ![0,8,9,0,0,0,0,10,0,0] 3600 600 := by
  constructor <;> decide +kernel

theorem branch59B_5 : Scarce source59 core59B aux59B domain59B 5 :=
  use_cone map59B_5 payable59B node59B_125

theorem map59B_6 :
    MapOK source59 core59B aux59B domain59B 6 (select bank59B ![0,1,2,3,4,5,7,8,10,11,12])
      ![0,1,2,3,4,5,0,6,7,0] ![0,8,9,0,0,0,0,10,0,0] 3600 600 := by
  constructor <;> decide +kernel

theorem branch59B_6 : Scarce source59 core59B aux59B domain59B 6 :=
  use_cone map59B_6 payable59B node59B_132

theorem map59B_8 :
    MapOK source59 core59B aux59B domain59B 8 (select bank59B ![0,1,2,3,4,5,6,7,10,11,12])
      ![0,1,2,3,4,5,6,7,0,0] ![0,8,9,0,0,0,0,10,0,0] 3600 600 := by
  constructor <;> decide +kernel

theorem branch59B_8 : Scarce source59 core59B aux59B domain59B 8 :=
  use_cone map59B_8 payable59B node59B_137

theorem ready59B : Ready source59 domain59B := by
  refine solve body59 (by decide +kernel) (by decide +kernel) cover59B ?_
  intro i hi
  simp only [core59B,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch59B_0
  · exact branch59B_3
  · exact branch59B_4
  · exact branch59B_5
  · exact branch59B_6
  · exact branch59B_8

end

end QubitSettings.Seven.Census.Thirteen.Loss
