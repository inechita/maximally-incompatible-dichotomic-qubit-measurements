import QubitMeasurements.Seven.TenJoint2143Ops01
import QubitMeasurements.Seven.TenJoint2143

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2143
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_1_0 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 0
      (select ledger selector0) ![0,0,0,1,2,3,4,5,6,7,8,9] ![0,0,10,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_0 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 0 :=
  use_cone map_1_0 allPaid node0

theorem map_1_4 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 4
      (select ledger selector64) ![0,0,1,2,0,3,4,5,6,7,8,9] ![0,0,10,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_4 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 4 :=
  use_cone map_1_4 allPaid node64

theorem map_1_5 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 5
      (select ledger selector75) ![0,0,1,2,3,0,4,5,6,7,8,9] ![0,0,10,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_5 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 5 :=
  use_cone map_1_5 allPaid node75

theorem map_1_8 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 8
      (select ledger selector76) ![0,0,1,2,3,4,5,6,0,7,8,9] ![0,0,10,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_8 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 8 :=
  use_cone map_1_8 allPaid node76

theorem map_1_9 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 9
      (select ledger selector83) ![0,0,1,2,3,4,5,6,7,0,8,9] ![0,0,10,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_9 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 9 :=
  use_cone map_1_9 allPaid node83

theorem map_1_11 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 11
      (select ledger selector84) ![0,0,1,2,3,4,5,6,7,8,9,0] ![0,0,10,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_11 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 11 :=
  use_cone map_1_11 allPaid node84

theorem map_2_0 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 0
      (select ledger selector85) ![0,0,0,1,2,3,4,5,6,7,8,9] ![0,10,0,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_0 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 0 :=
  use_cone map_2_0 allPaid node85

theorem map_2_4 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 4
      (select ledger selector164) ![0,1,0,2,0,3,4,5,6,7,8,9] ![0,10,0,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_4 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 4 :=
  use_cone map_2_4 allPaid node164

theorem map_2_5 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 5
      (select ledger selector203) ![0,1,0,2,3,0,4,5,6,7,8,9] ![0,10,0,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_5 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 5 :=
  use_cone map_2_5 allPaid node203

theorem map_2_8 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 8
      (select ledger selector204) ![0,1,0,2,3,4,5,6,0,7,8,9] ![0,10,0,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_8 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 8 :=
  use_cone map_2_8 allPaid node204

theorem map_2_9 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 9
      (select ledger selector205) ![0,1,0,2,3,4,5,6,7,0,8,9] ![0,10,0,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_9 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 9 :=
  use_cone map_2_9 allPaid node205

theorem map_2_11 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 11
      (select ledger selector206) ![0,1,0,2,3,4,5,6,7,8,9,0] ![0,10,0,11,0,0,0,12,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_11 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 11 :=
  use_cone map_2_11 allPaid node206

theorem remainder_1 : remainder 1 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_1_0
  · exact closed_1_4
  · exact closed_1_5
  · exact closed_1_8
  · exact closed_1_9
  · exact closed_1_11

theorem remainder_2 : remainder 2 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_2_0
  · exact closed_2_4
  · exact closed_2_5
  · exact closed_2_8
  · exact closed_2_9
  · exact closed_2_11


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2143
