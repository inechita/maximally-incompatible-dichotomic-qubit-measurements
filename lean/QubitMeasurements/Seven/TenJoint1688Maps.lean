import QubitMeasurements.Seven.TenJoint1688Ops00
import QubitMeasurements.Seven.TenJoint1688

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1688
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_0_1 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 1
      (select ledger selector15) ![0,0,0,1,2,3,4,5,6,7,8,9,10,11] ![0,0,12,13,0,14,0,0,0,0,0,0,15,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_1 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 1 :=
  use_cone map_0_1 allPaid node15

theorem map_0_4 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 4
      (select ledger selector16) ![0,0,1,2,0,3,4,5,6,7,8,9,10,11] ![0,0,12,13,0,14,0,0,0,0,0,0,15,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_4 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 4 :=
  use_cone map_0_4 allPaid node16

theorem map_0_7 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 7
      (select ledger selector17) ![0,0,1,2,3,4,5,0,6,7,8,9,10,11] ![0,0,12,13,0,14,0,0,0,0,0,0,15,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_7 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 7 :=
  use_cone map_0_7 allPaid node17

theorem map_0_8 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 8
      (select ledger selector18) ![0,0,1,2,3,4,5,6,0,7,8,9,10,11] ![0,0,12,13,0,14,0,0,0,0,0,0,15,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_8 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 8 :=
  use_cone map_0_8 allPaid node18

theorem map_0_10 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 10
      (select ledger selector36) ![0,0,1,2,3,4,5,6,7,8,0,9,10,11] ![0,0,12,13,0,14,0,0,0,0,0,0,15,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_10 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 10 :=
  use_cone map_0_10 allPaid node36

theorem map_0_11 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 11
      (select ledger selector37) ![0,0,1,2,3,4,5,6,7,8,9,0,10,11] ![0,0,12,13,0,14,0,0,0,0,0,0,15,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_11 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 11 :=
  use_cone map_0_11 allPaid node37

theorem map_12_1 :
    MapOK source core (hot.erase 12) (Finset.univ.erase 12) 1
      (select ledger selector38) ![0,0,1,2,3,4,5,6,7,8,9,10,0,11] ![12,0,13,14,0,15,0,0,0,0,0,0,0,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_12_1 :
    Scarce source core (hot.erase 12) (Finset.univ.erase 12) 1 :=
  use_cone map_12_1 allPaid node38

theorem map_12_4 :
    MapOK source core (hot.erase 12) (Finset.univ.erase 12) 4
      (select ledger selector39) ![0,1,2,3,0,4,5,6,7,8,9,10,0,11] ![12,0,13,14,0,15,0,0,0,0,0,0,0,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_12_4 :
    Scarce source core (hot.erase 12) (Finset.univ.erase 12) 4 :=
  use_cone map_12_4 allPaid node39

theorem map_12_7 :
    MapOK source core (hot.erase 12) (Finset.univ.erase 12) 7
      (select ledger selector40) ![0,1,2,3,4,5,6,0,7,8,9,10,0,11] ![12,0,13,14,0,15,0,0,0,0,0,0,0,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_12_7 :
    Scarce source core (hot.erase 12) (Finset.univ.erase 12) 7 :=
  use_cone map_12_7 allPaid node40

theorem map_12_8 :
    MapOK source core (hot.erase 12) (Finset.univ.erase 12) 8
      (select ledger selector41) ![0,1,2,3,4,5,6,7,0,8,9,10,0,11] ![12,0,13,14,0,15,0,0,0,0,0,0,0,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_12_8 :
    Scarce source core (hot.erase 12) (Finset.univ.erase 12) 8 :=
  use_cone map_12_8 allPaid node41

theorem map_12_10 :
    MapOK source core (hot.erase 12) (Finset.univ.erase 12) 10
      (select ledger selector55) ![0,1,2,3,4,5,6,7,8,9,0,10,0,11] ![12,0,13,14,0,15,0,0,0,0,0,0,0,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_12_10 :
    Scarce source core (hot.erase 12) (Finset.univ.erase 12) 10 :=
  use_cone map_12_10 allPaid node55

theorem map_12_11 :
    MapOK source core (hot.erase 12) (Finset.univ.erase 12) 11
      (select ledger selector56) ![0,1,2,3,4,5,6,7,8,9,10,0,0,11] ![12,0,13,14,0,15,0,0,0,0,0,0,0,16] 60 60 := by
  constructor <;> decide +kernel

theorem closed_12_11 :
    Scarce source core (hot.erase 12) (Finset.univ.erase 12) 11 :=
  use_cone map_12_11 allPaid node56

theorem remainder_0 : remainder 0 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_0_1
  · exact closed_0_4
  · exact closed_0_7
  · exact closed_0_8
  · exact closed_0_10
  · exact closed_0_11

theorem remainder_12 : remainder 12 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_12_1
  · exact closed_12_4
  · exact closed_12_7
  · exact closed_12_8
  · exact closed_12_10
  · exact closed_12_11


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1688
