import QubitMeasurements.Seven.LossTree283Part1

/-! The 6 complementary branches for 283. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem map283_0 :
    MapOK source283 core283 aux283 domain283 0 (select bank283 ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16])
      ![0,0,1,2,3,4,5,6,7,8,9,10] ![0,11,12,0,0,0,0,13,0,0,14,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch283_0 : Scarce source283 core283 aux283 domain283 0 :=
  use_cone map283_0 payable283 node283_10

theorem map283_3 :
    MapOK source283 core283 aux283 domain283 3 (select bank283 ![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16])
      ![0,1,2,0,3,4,5,6,7,8,9,10] ![0,11,12,0,0,0,0,13,0,0,14,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch283_3 : Scarce source283 core283 aux283 domain283 3 :=
  use_cone map283_3 payable283 node283_21

theorem map283_4 :
    MapOK source283 core283 aux283 domain283 4 (select bank283 ![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16])
      ![0,1,2,3,0,4,5,6,7,8,9,10] ![0,11,12,0,0,0,0,13,0,0,14,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch283_4 : Scarce source283 core283 aux283 domain283 4 :=
  use_cone map283_4 payable283 node283_32

theorem map283_5 :
    MapOK source283 core283 aux283 domain283 5 (select bank283 ![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16])
      ![0,1,2,3,4,0,5,6,7,8,9,10] ![0,11,12,0,0,0,0,13,0,0,14,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch283_5 : Scarce source283 core283 aux283 domain283 5 :=
  use_cone map283_5 payable283 node283_43

theorem map283_8 :
    MapOK source283 core283 aux283 domain283 8 (select bank283 ![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16])
      ![0,1,2,3,4,5,6,7,0,8,9,10] ![0,11,12,0,0,0,0,13,0,0,14,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch283_8 : Scarce source283 core283 aux283 domain283 8 :=
  use_cone map283_8 payable283 node283_50

theorem map283_9 :
    MapOK source283 core283 aux283 domain283 9 (select bank283 ![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16])
      ![0,1,2,3,4,5,6,7,8,0,9,10] ![0,11,12,0,0,0,0,13,0,0,14,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch283_9 : Scarce source283 core283 aux283 domain283 9 :=
  use_cone map283_9 payable283 node283_61

theorem ready283 : Ready source283 domain283 := by
  refine solve body283 (by decide +kernel) (by decide +kernel) cover283 ?_
  intro i hi
  simp only [core283,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch283_0
  · exact branch283_3
  · exact branch283_4
  · exact branch283_5
  · exact branch283_8
  · exact branch283_9

end

end QubitSettings.Seven.Census.Thirteen.Loss
