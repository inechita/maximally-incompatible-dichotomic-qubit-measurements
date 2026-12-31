import QubitMeasurements.Seven.TenJoint630Ops00
import QubitMeasurements.Seven.TenJoint630

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint630
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_1x4_0 :
    MapOK source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 0
      (select ledger selector0) ![0,0,0,1,0,2,3,4,5,6,7,8] ![0,0,0,0,0,9,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x4_0 :
    Scarce source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 0 :=
  use_cone map_1x4_0 allPaid node0

theorem map_1x4_2 :
    MapOK source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 2
      (select ledger selector1) ![0,0,0,1,0,2,3,4,5,6,7,8] ![0,0,0,0,0,9,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x4_2 :
    Scarce source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 2 :=
  use_cone map_1x4_2 allPaid node1

theorem map_1x4_3 :
    MapOK source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 3
      (select ledger selector22) ![0,0,1,0,0,2,3,4,5,6,7,8] ![0,0,0,0,0,9,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x4_3 :
    Scarce source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 3 :=
  use_cone map_1x4_3 allPaid node22

theorem map_1x4_7 :
    MapOK source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 7
      (select ledger selector23) ![0,0,1,2,0,3,4,0,5,6,7,8] ![0,0,0,0,0,9,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x4_7 :
    Scarce source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 7 :=
  use_cone map_1x4_7 allPaid node23

theorem map_1x4_8 :
    MapOK source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 8
      (select ledger selector24) ![0,0,1,2,0,3,4,5,0,6,7,8] ![0,0,0,0,0,9,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x4_8 :
    Scarce source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 8 :=
  use_cone map_1x4_8 allPaid node24

theorem map_1x4_11 :
    MapOK source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 11
      (select ledger selector25) ![0,0,1,2,0,3,4,5,6,7,8,0] ![0,0,0,0,0,9,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x4_11 :
    Scarce source core ((hot.erase 1).erase 4) ((Finset.univ.erase 1).erase 4) 11 :=
  use_cone map_1x4_11 allPaid node25

theorem map_1x5_0 :
    MapOK source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 0
      (select ledger selector26) ![0,0,0,1,2,0,3,4,5,6,7,8] ![0,0,0,0,9,0,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x5_0 :
    Scarce source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 0 :=
  use_cone map_1x5_0 allPaid node26

theorem map_1x5_2 :
    MapOK source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 2
      (select ledger selector27) ![0,0,0,1,2,0,3,4,5,6,7,8] ![0,0,0,0,9,0,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x5_2 :
    Scarce source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 2 :=
  use_cone map_1x5_2 allPaid node27

theorem map_1x5_3 :
    MapOK source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 3
      (select ledger selector28) ![0,0,1,0,2,0,3,4,5,6,7,8] ![0,0,0,0,9,0,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x5_3 :
    Scarce source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 3 :=
  use_cone map_1x5_3 allPaid node28

theorem map_1x5_7 :
    MapOK source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 7
      (select ledger selector29) ![0,0,1,2,3,0,4,0,5,6,7,8] ![0,0,0,0,9,0,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x5_7 :
    Scarce source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 7 :=
  use_cone map_1x5_7 allPaid node29

theorem map_1x5_8 :
    MapOK source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 8
      (select ledger selector30) ![0,0,1,2,3,0,4,5,0,6,7,8] ![0,0,0,0,9,0,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x5_8 :
    Scarce source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 8 :=
  use_cone map_1x5_8 allPaid node30

theorem map_1x5_11 :
    MapOK source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 11
      (select ledger selector37) ![0,0,1,2,3,0,4,5,6,7,8,0] ![0,0,0,0,9,0,10,0,0,11,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x5_11 :
    Scarce source core ((hot.erase 1).erase 5) ((Finset.univ.erase 1).erase 5) 11 :=
  use_cone map_1x5_11 allPaid node37

theorem map_9x4_0 :
    MapOK source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 0
      (select ledger selector38) ![0,0,1,2,0,3,4,5,6,0,7,8] ![0,9,0,0,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x4_0 :
    Scarce source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 0 :=
  use_cone map_9x4_0 allPaid node38

theorem map_9x4_2 :
    MapOK source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 2
      (select ledger selector39) ![0,1,0,2,0,3,4,5,6,0,7,8] ![0,9,0,0,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x4_2 :
    Scarce source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 2 :=
  use_cone map_9x4_2 allPaid node39

theorem map_9x4_3 :
    MapOK source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 3
      (select ledger selector40) ![0,1,2,0,0,3,4,5,6,0,7,8] ![0,9,0,0,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x4_3 :
    Scarce source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 3 :=
  use_cone map_9x4_3 allPaid node40

theorem map_9x4_7 :
    MapOK source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 7
      (select ledger selector41) ![0,1,2,3,0,4,5,0,6,0,7,8] ![0,9,0,0,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x4_7 :
    Scarce source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 7 :=
  use_cone map_9x4_7 allPaid node41

theorem map_9x4_8 :
    MapOK source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 8
      (select ledger selector61) ![0,1,2,3,0,4,5,6,0,0,7,8] ![0,9,0,0,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x4_8 :
    Scarce source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 8 :=
  use_cone map_9x4_8 allPaid node61

theorem map_9x4_11 :
    MapOK source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 11
      (select ledger selector62) ![0,1,2,3,0,4,5,6,7,0,8,0] ![0,9,0,0,0,10,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x4_11 :
    Scarce source core ((hot.erase 9).erase 4) ((Finset.univ.erase 9).erase 4) 11 :=
  use_cone map_9x4_11 allPaid node62

theorem map_9x5_0 :
    MapOK source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 0
      (select ledger selector63) ![0,0,1,2,3,0,4,5,6,0,7,8] ![0,9,0,0,10,0,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x5_0 :
    Scarce source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 0 :=
  use_cone map_9x5_0 allPaid node63

theorem map_9x5_2 :
    MapOK source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 2
      (select ledger selector64) ![0,1,0,2,3,0,4,5,6,0,7,8] ![0,9,0,0,10,0,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x5_2 :
    Scarce source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 2 :=
  use_cone map_9x5_2 allPaid node64

theorem map_9x5_3 :
    MapOK source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 3
      (select ledger selector65) ![0,1,2,0,3,0,4,5,6,0,7,8] ![0,9,0,0,10,0,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x5_3 :
    Scarce source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 3 :=
  use_cone map_9x5_3 allPaid node65

theorem map_9x5_7 :
    MapOK source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 7
      (select ledger selector76) ![0,1,2,3,4,0,5,0,6,0,7,8] ![0,9,0,0,10,0,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x5_7 :
    Scarce source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 7 :=
  use_cone map_9x5_7 allPaid node76

theorem map_9x5_8 :
    MapOK source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 8
      (select ledger selector77) ![0,1,2,3,4,0,5,6,0,0,7,8] ![0,9,0,0,10,0,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x5_8 :
    Scarce source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 8 :=
  use_cone map_9x5_8 allPaid node77

theorem map_9x5_11 :
    MapOK source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 11
      (select ledger selector78) ![0,1,2,3,4,0,5,6,7,0,8,0] ![0,9,0,0,10,0,11,0,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9x5_11 :
    Scarce source core ((hot.erase 9).erase 5) ((Finset.univ.erase 9).erase 5) 11 :=
  use_cone map_9x5_11 allPaid node78

theorem remainder_1x4 : remainder 1 4 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_1x4_0
  · exact closed_1x4_2
  · exact closed_1x4_3
  · exact closed_1x4_7
  · exact closed_1x4_8
  · exact closed_1x4_11

theorem remainder_1x5 : remainder 1 5 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_1x5_0
  · exact closed_1x5_2
  · exact closed_1x5_3
  · exact closed_1x5_7
  · exact closed_1x5_8
  · exact closed_1x5_11

theorem remainder_9x4 : remainder 9 4 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_9x4_0
  · exact closed_9x4_2
  · exact closed_9x4_3
  · exact closed_9x4_7
  · exact closed_9x4_8
  · exact closed_9x4_11

theorem remainder_9x5 : remainder 9 5 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_9x5_0
  · exact closed_9x5_2
  · exact closed_9x5_3
  · exact closed_9x5_7
  · exact closed_9x5_8
  · exact closed_9x5_11


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint630
