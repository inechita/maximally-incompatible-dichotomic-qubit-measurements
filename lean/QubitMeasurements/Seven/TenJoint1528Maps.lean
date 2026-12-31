import QubitMeasurements.Seven.TenJoint1528Ops04
import QubitMeasurements.Seven.TenJoint1528

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_1_0 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 0
      (select ledger selector35) ![0,0,0,1,2,3,4,5,6,7,8] ![0,0,9,0,10,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_0 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 0 :=
  use_cone map_1_0 allPaid node35

theorem map_1_3 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 3
      (select ledger selector36) ![0,0,1,0,2,3,4,5,6,7,8] ![0,0,9,0,10,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_3 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 3 :=
  use_cone map_1_3 allPaid node36

theorem map_1_5 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 5
      (select ledger selector101) ![0,0,1,2,3,0,4,5,6,7,8] ![0,0,9,0,10,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_5 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 5 :=
  use_cone map_1_5 allPaid node101

theorem map_1_6 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 6
      (select ledger selector102) ![0,0,1,2,3,4,0,5,6,7,8] ![0,0,9,0,10,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_6 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 6 :=
  use_cone map_1_6 allPaid node102

theorem map_1_7 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 7
      (select ledger selector103) ![0,0,1,2,3,4,5,0,6,7,8] ![0,0,9,0,10,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_7 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 7 :=
  use_cone map_1_7 allPaid node103

theorem map_1_9 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 9
      (select ledger selector104) ![0,0,1,2,3,4,5,6,7,0,8] ![0,0,9,0,10,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_9 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 9 :=
  use_cone map_1_9 allPaid node104

theorem map_4_0 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 0
      (select ledger selector113) ![0,0,1,2,0,3,4,5,6,7,8] ![0,9,10,0,0,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_0 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 0 :=
  use_cone map_4_0 allPaid node113

theorem map_4_3 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 3
      (select ledger selector114) ![0,1,2,0,0,3,4,5,6,7,8] ![0,9,10,0,0,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_3 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 3 :=
  use_cone map_4_3 allPaid node114

theorem map_4_5 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 5
      (select ledger selector131) ![0,1,2,3,0,0,4,5,6,7,8] ![0,9,10,0,0,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_5 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 5 :=
  use_cone map_4_5 allPaid node131

theorem map_4_6 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 6
      (select ledger selector132) ![0,1,2,3,0,4,0,5,6,7,8] ![0,9,10,0,0,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_6 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 6 :=
  use_cone map_4_6 allPaid node132

theorem map_4_7 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 7
      (select ledger selector133) ![0,1,2,3,0,4,5,0,6,7,8] ![0,9,10,0,0,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_7 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 7 :=
  use_cone map_4_7 allPaid node133

theorem map_4_9 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 9
      (select ledger selector134) ![0,1,2,3,0,4,5,6,7,0,8] ![0,9,10,0,0,0,0,0,11,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_9 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 9 :=
  use_cone map_4_9 allPaid node134

theorem remainder_1 : remainder 1 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_1_0
  · exact closed_1_3
  · exact closed_1_5
  · exact closed_1_6
  · exact closed_1_7
  · exact closed_1_9

theorem remainder_4 : remainder 4 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_4_0
  · exact closed_4_3
  · exact closed_4_5
  · exact closed_4_6
  · exact closed_4_7
  · exact closed_4_9


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
