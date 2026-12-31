import QubitMeasurements.Seven.TenJoint3826Ops00
import QubitMeasurements.Seven.TenJoint3826

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3826
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_5_0 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 0
      (select ledger selector0) ![0,0,1,2,3,0,4,5,6,7,8,9,10] ![0,0,0,0,11,0,12,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5_0 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 0 :=
  use_cone map_5_0 allPaid node0

theorem map_5_2 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 2
      (select ledger selector14) ![0,1,0,2,3,0,4,5,6,7,8,9,10] ![0,0,0,0,11,0,12,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5_2 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 2 :=
  use_cone map_5_2 allPaid node14

theorem map_5_3 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 3
      (select ledger selector15) ![0,1,2,0,3,0,4,5,6,7,8,9,10] ![0,0,0,0,11,0,12,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5_3 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 3 :=
  use_cone map_5_3 allPaid node15

theorem map_5_7 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 7
      (select ledger selector25) ![0,1,2,3,4,0,5,0,6,7,8,9,10] ![0,0,0,0,11,0,12,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5_7 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 7 :=
  use_cone map_5_7 allPaid node25

theorem map_5_9 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 9
      (select ledger selector26) ![0,1,2,3,4,0,5,6,7,0,8,9,10] ![0,0,0,0,11,0,12,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5_9 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 9 :=
  use_cone map_5_9 allPaid node26

theorem map_5_11 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 11
      (select ledger selector27) ![0,1,2,3,4,0,5,6,7,8,9,0,10] ![0,0,0,0,11,0,12,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5_11 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 11 :=
  use_cone map_5_11 allPaid node27

theorem map_6_0 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 0
      (select ledger selector32) ![0,0,1,2,3,4,0,5,6,7,8,9,10] ![0,0,0,0,11,12,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_0 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 0 :=
  use_cone map_6_0 allPaid node32

theorem map_6_2 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 2
      (select ledger selector58) ![0,1,0,2,3,4,0,5,6,7,8,9,10] ![0,0,0,0,11,12,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_2 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 2 :=
  use_cone map_6_2 allPaid node58

theorem map_6_3 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 3
      (select ledger selector75) ![0,1,2,0,3,4,0,5,6,7,8,9,10] ![0,0,0,0,11,12,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_3 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 3 :=
  use_cone map_6_3 allPaid node75

theorem map_6_7 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 7
      (select ledger selector80) ![0,1,2,3,4,5,0,0,6,7,8,9,10] ![0,0,0,0,11,12,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_7 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 7 :=
  use_cone map_6_7 allPaid node80

theorem map_6_9 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 9
      (select ledger selector81) ![0,1,2,3,4,5,0,6,7,0,8,9,10] ![0,0,0,0,11,12,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_9 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 9 :=
  use_cone map_6_9 allPaid node81

theorem map_6_11 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 11
      (select ledger selector82) ![0,1,2,3,4,5,0,6,7,8,9,0,10] ![0,0,0,0,11,12,0,0,13,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_11 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 11 :=
  use_cone map_6_11 allPaid node82

theorem remainder_5 : remainder 5 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_5_0
  · exact closed_5_2
  · exact closed_5_3
  · exact closed_5_7
  · exact closed_5_9
  · exact closed_5_11

theorem remainder_6 : remainder 6 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_6_0
  · exact closed_6_2
  · exact closed_6_3
  · exact closed_6_7
  · exact closed_6_9
  · exact closed_6_11


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3826
