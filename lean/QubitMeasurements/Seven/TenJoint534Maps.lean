import QubitMeasurements.Seven.TenJoint534Ops00
import QubitMeasurements.Seven.TenJoint534

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint534
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_0_1 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 1
      (select ledger selector15) ![0,0,0,1,2,3,4,5,6,7,8,9,10,11] ![0,0,12,13,0,0,0,0,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_1 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 1 :=
  use_cone map_0_1 allPaid node15

theorem map_0_4 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 4
      (select ledger selector16) ![0,0,1,2,0,3,4,5,6,7,8,9,10,11] ![0,0,12,13,0,0,0,0,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_4 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 4 :=
  use_cone map_0_4 allPaid node16

theorem map_0_5 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 5
      (select ledger selector17) ![0,0,1,2,3,0,4,5,6,7,8,9,10,11] ![0,0,12,13,0,0,0,0,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_5 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 5 :=
  use_cone map_0_5 allPaid node17

theorem map_0_9 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 9
      (select ledger selector18) ![0,0,1,2,3,4,5,6,7,0,8,9,10,11] ![0,0,12,13,0,0,0,0,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_9 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 9 :=
  use_cone map_0_9 allPaid node18

theorem map_0_11 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 11
      (select ledger selector98) ![0,0,1,2,3,4,5,6,7,8,9,0,10,11] ![0,0,12,13,0,0,0,0,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_11 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 11 :=
  use_cone map_0_11 allPaid node98

theorem map_0_12 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 12
      (select ledger selector99) ![0,0,1,2,3,4,5,6,7,8,9,10,0,11] ![0,0,12,13,0,0,0,0,0,0,0,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_12 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 12 :=
  use_cone map_0_12 allPaid node99

theorem map_13_1 :
    MapOK source core (hot.erase 13) (Finset.univ.erase 13) 1
      (select ledger selector100) ![0,0,1,2,3,4,5,6,7,8,9,10,11,0] ![12,0,13,14,0,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_13_1 :
    Scarce source core (hot.erase 13) (Finset.univ.erase 13) 1 :=
  use_cone map_13_1 allPaid node100

theorem map_13_4 :
    MapOK source core (hot.erase 13) (Finset.univ.erase 13) 4
      (select ledger selector101) ![0,1,2,3,0,4,5,6,7,8,9,10,11,0] ![12,0,13,14,0,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_13_4 :
    Scarce source core (hot.erase 13) (Finset.univ.erase 13) 4 :=
  use_cone map_13_4 allPaid node101

theorem map_13_5 :
    MapOK source core (hot.erase 13) (Finset.univ.erase 13) 5
      (select ledger selector102) ![0,1,2,3,4,0,5,6,7,8,9,10,11,0] ![12,0,13,14,0,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_13_5 :
    Scarce source core (hot.erase 13) (Finset.univ.erase 13) 5 :=
  use_cone map_13_5 allPaid node102

theorem map_13_9 :
    MapOK source core (hot.erase 13) (Finset.univ.erase 13) 9
      (select ledger selector103) ![0,1,2,3,4,5,6,7,8,0,9,10,11,0] ![12,0,13,14,0,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_13_9 :
    Scarce source core (hot.erase 13) (Finset.univ.erase 13) 9 :=
  use_cone map_13_9 allPaid node103

theorem map_13_11 :
    MapOK source core (hot.erase 13) (Finset.univ.erase 13) 11
      (select ledger selector122) ![0,1,2,3,4,5,6,7,8,9,10,0,11,0] ![12,0,13,14,0,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_13_11 :
    Scarce source core (hot.erase 13) (Finset.univ.erase 13) 11 :=
  use_cone map_13_11 allPaid node122

theorem map_13_12 :
    MapOK source core (hot.erase 13) (Finset.univ.erase 13) 12
      (select ledger selector123) ![0,1,2,3,4,5,6,7,8,9,10,11,0,0] ![12,0,13,14,0,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_13_12 :
    Scarce source core (hot.erase 13) (Finset.univ.erase 13) 12 :=
  use_cone map_13_12 allPaid node123

theorem remainder_0 : remainder 0 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_0_1
  · exact closed_0_4
  · exact closed_0_5
  · exact closed_0_9
  · exact closed_0_11
  · exact closed_0_12

theorem remainder_13 : remainder 13 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_13_1
  · exact closed_13_4
  · exact closed_13_5
  · exact closed_13_9
  · exact closed_13_11
  · exact closed_13_12


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint534
