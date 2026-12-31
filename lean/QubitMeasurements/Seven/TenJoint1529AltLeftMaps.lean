import QubitMeasurements.Seven.TenJoint1529AltLeftOps00
import QubitMeasurements.Seven.TenJoint1529AltLeft

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_1_0 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 0
      (select ledger selector0) ![0,0,0,1,2,3,4,5,6,7,8,9] ![0,0,10,0,11,0,12,0,13,0,0,14] 360 60 := by
  constructor <;> decide +kernel

theorem closed_1_0 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 0 :=
  use_cone map_1_0 allPaid node0

theorem map_1_3 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 3
      (select ledger selector1) ![0,0,1,0,2,3,4,5,6,7,8,9] ![0,0,10,0,11,0,12,0,13,0,0,14] 120 60 := by
  constructor <;> decide +kernel

theorem closed_1_3 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 3 :=
  use_cone map_1_3 allPaid node1

theorem map_1_5 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 5
      (select ledger selector2) ![0,0,1,2,3,0,4,5,6,7,8,9] ![0,0,10,0,11,0,12,0,13,0,0,14] 120 60 := by
  constructor <;> decide +kernel

theorem closed_1_5 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 5 :=
  use_cone map_1_5 allPaid node2

theorem map_1_7 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 7
      (select ledger selector3) ![0,0,1,2,3,4,5,0,6,7,8,9] ![0,0,10,0,11,0,12,0,13,0,0,14] 120 60 := by
  constructor <;> decide +kernel

theorem closed_1_7 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 7 :=
  use_cone map_1_7 allPaid node3

theorem map_1_9 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 9
      (select ledger selector4) ![0,0,1,2,3,4,5,6,7,0,8,9] ![0,0,10,0,11,0,12,0,13,0,0,14] 120 60 := by
  constructor <;> decide +kernel

theorem closed_1_9 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 9 :=
  use_cone map_1_9 allPaid node4

theorem map_1_10 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 10
      (select ledger selector5) ![0,0,1,2,3,4,5,6,7,8,0,9] ![0,0,10,0,11,0,12,0,13,0,0,14] 120 60 := by
  constructor <;> decide +kernel

theorem closed_1_10 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 10 :=
  use_cone map_1_10 allPaid node5

theorem map_4_0 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 0
      (select ledger selector30) ![0,0,1,2,0,3,4,5,6,7,8,9] ![0,10,11,0,0,0,12,0,13,0,0,14] 720 60 := by
  constructor <;> decide +kernel

theorem closed_4_0 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 0 :=
  use_cone map_4_0 allPaid node30

theorem map_4_3 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 3
      (select ledger selector31) ![0,1,2,0,0,3,4,5,6,7,8,9] ![0,10,11,0,0,0,12,0,13,0,0,14] 120 60 := by
  constructor <;> decide +kernel

theorem closed_4_3 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 3 :=
  use_cone map_4_3 allPaid node31

theorem map_4_5 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 5
      (select ledger selector32) ![0,1,2,3,0,0,4,5,6,7,8,9] ![0,10,11,0,0,0,12,0,13,0,0,14] 120 60 := by
  constructor <;> decide +kernel

theorem closed_4_5 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 5 :=
  use_cone map_4_5 allPaid node32

theorem map_4_7 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 7
      (select ledger selector33) ![0,1,2,3,0,4,5,0,6,7,8,9] ![0,10,11,0,0,0,12,0,13,0,0,14] 480 60 := by
  constructor <;> decide +kernel

theorem closed_4_7 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 7 :=
  use_cone map_4_7 allPaid node33

theorem map_4_9 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 9
      (select ledger selector34) ![0,1,2,3,0,4,5,6,7,0,8,9] ![0,10,11,0,0,0,12,0,13,0,0,14] 1200 60 := by
  constructor <;> decide +kernel

theorem closed_4_9 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 9 :=
  use_cone map_4_9 allPaid node34

theorem map_4_10 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 10
      (select ledger selector35) ![0,1,2,3,0,4,5,6,7,8,0,9] ![0,10,11,0,0,0,12,0,13,0,0,14] 120 60 := by
  constructor <;> decide +kernel

theorem closed_4_10 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 10 :=
  use_cone map_4_10 allPaid node35

theorem remainder_1 : remainder 1 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_1_0
  · exact closed_1_3
  · exact closed_1_5
  · exact closed_1_7
  · exact closed_1_9
  · exact closed_1_10

theorem remainder_4 : remainder 4 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_4_0
  · exact closed_4_3
  · exact closed_4_5
  · exact closed_4_7
  · exact closed_4_9
  · exact closed_4_10


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
