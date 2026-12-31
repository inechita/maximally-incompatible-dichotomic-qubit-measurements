import QubitMeasurements.Seven.TenJoint1529AltRightOps02
import QubitMeasurements.Seven.TenJoint1529AltRight

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_2_1 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 1
      (select ledger selector0) ![0,0,0,1,2,3,4,5,6,7,8,9] ![10,0,0,11,12,0,0,0,0,13,0,14] 840 60 := by
  constructor <;> decide +kernel

theorem closed_2_1 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 1 :=
  use_cone map_2_1 allPaid node0

theorem map_2_5 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 5
      (select ledger selector1) ![0,1,0,2,3,0,4,5,6,7,8,9] ![10,0,0,11,12,0,0,0,0,13,0,14] 360 60 := by
  constructor <;> decide +kernel

theorem closed_2_5 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 5 :=
  use_cone map_2_5 allPaid node1

theorem map_2_6 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 6
      (select ledger selector26) ![0,1,0,2,3,4,0,5,6,7,8,9] ![10,0,0,11,12,0,0,0,0,13,0,14] 600 60 := by
  constructor <;> decide +kernel

theorem closed_2_6 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 6 :=
  use_cone map_2_6 allPaid node26

theorem map_2_7 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 7
      (select ledger selector27) ![0,1,0,2,3,4,5,0,6,7,8,9] ![10,0,0,11,12,0,0,0,0,13,0,14] 960 60 := by
  constructor <;> decide +kernel

theorem closed_2_7 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 7 :=
  use_cone map_2_7 allPaid node27

theorem map_2_8 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 8
      (select ledger selector38) ![0,1,0,2,3,4,5,6,0,7,8,9] ![10,0,0,11,12,0,0,0,0,13,0,14] 900 60 := by
  constructor <;> decide +kernel

theorem closed_2_8 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 8 :=
  use_cone map_2_8 allPaid node38

theorem map_2_10 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 10
      (select ledger selector39) ![0,1,0,2,3,4,5,6,7,8,0,9] ![10,0,0,11,12,0,0,0,0,13,0,14] 480 60 := by
  constructor <;> decide +kernel

theorem closed_2_10 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 10 :=
  use_cone map_2_10 allPaid node39

theorem map_3_1 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 1
      (select ledger selector40) ![0,0,1,0,2,3,4,5,6,7,8,9] ![10,0,11,0,12,0,0,0,0,13,0,14] 360 60 := by
  constructor <;> decide +kernel

theorem closed_3_1 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 1 :=
  use_cone map_3_1 allPaid node40

theorem map_3_5 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 5
      (select ledger selector41) ![0,1,2,0,3,0,4,5,6,7,8,9] ![10,0,11,0,12,0,0,0,0,13,0,14] 120 60 := by
  constructor <;> decide +kernel

theorem closed_3_5 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 5 :=
  use_cone map_3_5 allPaid node41

theorem map_3_6 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 6
      (select ledger selector42) ![0,1,2,0,3,4,0,5,6,7,8,9] ![10,0,11,0,12,0,0,0,0,13,0,14] 840 60 := by
  constructor <;> decide +kernel

theorem closed_3_6 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 6 :=
  use_cone map_3_6 allPaid node42

theorem map_3_7 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 7
      (select ledger selector43) ![0,1,2,0,3,4,5,0,6,7,8,9] ![10,0,11,0,12,0,0,0,0,13,0,14] 120 60 := by
  constructor <;> decide +kernel

theorem closed_3_7 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 7 :=
  use_cone map_3_7 allPaid node43

theorem map_3_8 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 8
      (select ledger selector44) ![0,1,2,0,3,4,5,6,0,7,8,9] ![10,0,11,0,12,0,0,0,0,13,0,14] 600 60 := by
  constructor <;> decide +kernel

theorem closed_3_8 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 8 :=
  use_cone map_3_8 allPaid node44

theorem map_3_10 :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 10
      (select ledger selector45) ![0,1,2,0,3,4,5,6,7,8,0,9] ![10,0,11,0,12,0,0,0,0,13,0,14] 120 60 := by
  constructor <;> decide +kernel

theorem closed_3_10 :
    Scarce source core (hot.erase 3) (Finset.univ.erase 3) 10 :=
  use_cone map_3_10 allPaid node45

theorem remainder_2 : remainder 2 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_2_1
  · exact closed_2_5
  · exact closed_2_6
  · exact closed_2_7
  · exact closed_2_8
  · exact closed_2_10

theorem remainder_3 : remainder 3 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_3_1
  · exact closed_3_5
  · exact closed_3_6
  · exact closed_3_7
  · exact closed_3_8
  · exact closed_3_10


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
