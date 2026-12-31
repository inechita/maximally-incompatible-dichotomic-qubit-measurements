import QubitMeasurements.Seven.TenJoint1640Ops02
import QubitMeasurements.Seven.TenJoint1640

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1640
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_2_0 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 0
      (select ledger selector97) ![0,0,0,1,2,3,4,5,6,7,8,9] ![0,0,0,10,0,0,11,12,13,0,14,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_0 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 0 :=
  use_cone map_2_0 allPaid node97

theorem map_2_1 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 1
      (select ledger selector98) ![0,0,0,1,2,3,4,5,6,7,8,9] ![0,0,0,10,0,0,11,12,13,0,14,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_1 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 1 :=
  use_cone map_2_1 allPaid node98

theorem map_2_4 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 4
      (select ledger selector99) ![0,1,0,2,0,3,4,5,6,7,8,9] ![0,0,0,10,0,0,11,12,13,0,14,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_4 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 4 :=
  use_cone map_2_4 allPaid node99

theorem map_2_5 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 5
      (select ledger selector100) ![0,1,0,2,3,0,4,5,6,7,8,9] ![0,0,0,10,0,0,11,12,13,0,14,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_5 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 5 :=
  use_cone map_2_5 allPaid node100

theorem map_2_9 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 9
      (select ledger selector107) ![0,1,0,2,3,4,5,6,7,0,8,9] ![0,0,0,10,0,0,11,12,13,0,14,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_9 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 9 :=
  use_cone map_2_9 allPaid node107

theorem map_2_11 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 11
      (select ledger selector118) ![0,1,0,2,3,4,5,6,7,8,9,0] ![0,0,0,10,0,0,11,12,13,0,14,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_11 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 11 :=
  use_cone map_2_11 allPaid node118

theorem map_3_0 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 0
      (select ledger selector337) ![0,0,1,0,2,3,4,5,6,7,8,9] ![0,0,0,0,0,0,10,11,12,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_3_0 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 0 :=
  use_cone map_3_0 allPaid node337

theorem map_3_1 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 1
      (select ledger selector338) ![0,0,1,0,2,3,4,5,6,7,8,9] ![0,0,0,0,0,0,10,11,12,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_3_1 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 1 :=
  use_cone map_3_1 allPaid node338

theorem map_3_4 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 4
      (select ledger selector346) ![0,1,2,0,0,3,4,5,6,7,8,9] ![0,0,0,0,0,0,10,11,12,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_3_4 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 4 :=
  use_cone map_3_4 allPaid node346

theorem map_3_5 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 5
      (select ledger selector347) ![0,1,2,0,3,0,4,5,6,7,8,9] ![0,0,0,0,0,0,10,11,12,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_3_5 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 5 :=
  use_cone map_3_5 allPaid node347

theorem map_3_9 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 9
      (select ledger selector360) ![0,1,2,0,3,4,5,6,7,0,8,9] ![0,0,0,0,0,0,10,11,12,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_3_9 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 9 :=
  use_cone map_3_9 allPaid node360

theorem map_3_11 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 11
      (select ledger selector361) ![0,1,2,0,3,4,5,6,7,8,9,0] ![0,0,0,0,0,0,10,11,12,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_3_11 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 11 :=
  use_cone map_3_11 allPaid node361

theorem remainder_2 : remainder 2 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_2_0
  · exact closed_2_1
  · exact closed_2_4
  · exact closed_2_5
  · exact closed_2_9
  · exact closed_2_11

theorem remainder_3 : remainder 3 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_3_0
  · exact closed_3_1
  · exact closed_3_4
  · exact closed_3_5
  · exact closed_3_9
  · exact closed_3_11


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1640
