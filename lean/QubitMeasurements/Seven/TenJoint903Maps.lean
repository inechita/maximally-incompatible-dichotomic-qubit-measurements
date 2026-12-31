import QubitMeasurements.Seven.TenJoint903Ops08
import QubitMeasurements.Seven.TenJoint903

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_2_1 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 1
      (select ledger selector281) ![0,0,0,1,2,3,4,5,6,7,8,9,10] ![11,0,0,12,0,0,13,14,0,0,15,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_1 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 1 :=
  use_cone map_2_1 allPaid node281

theorem map_2_4 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 4
      (select ledger selector440) ![0,1,0,2,0,3,4,5,6,7,8,9,10] ![11,0,0,12,0,0,13,14,0,0,15,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_4 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 4 :=
  use_cone map_2_4 allPaid node440

theorem map_2_5 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 5
      (select ledger selector450) ![0,1,0,2,3,0,4,5,6,7,8,9,10] ![11,0,0,12,0,0,13,14,0,0,15,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_5 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 5 :=
  use_cone map_2_5 allPaid node450

theorem map_2_8 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 8
      (select ledger selector789) ![0,1,0,2,3,4,5,6,0,7,8,9,10] ![11,0,0,12,0,0,13,14,0,0,15,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_8 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 8 :=
  use_cone map_2_8 allPaid node789

theorem map_2_11 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 11
      (select ledger selector1084) ![0,1,0,2,3,4,5,6,7,8,9,0,10] ![11,0,0,12,0,0,13,14,0,0,15,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_11 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 11 :=
  use_cone map_2_11 allPaid node1084

theorem map_2_12 :
    MapOK source core (hot.erase 2) (Finset.univ.erase 2) 12
      (select ledger selector1093) ![0,1,0,2,3,4,5,6,7,8,9,10,0] ![11,0,0,12,0,0,13,14,0,0,15,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2_12 :
    Scarce source core (hot.erase 2) (Finset.univ.erase 2) 12 :=
  use_cone map_2_12 allPaid node1093

theorem map_10_1 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 1
      (select ledger selector1111) ![0,0,1,2,3,4,5,6,7,8,0,9,10] ![11,0,12,13,0,0,14,15,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_10_1 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 1 :=
  use_cone map_10_1 allPaid node1111

theorem map_10_4 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 4
      (select ledger selector1112) ![0,1,2,3,0,4,5,6,7,8,0,9,10] ![11,0,12,13,0,0,14,15,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_10_4 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 4 :=
  use_cone map_10_4 allPaid node1112

theorem map_10_5 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 5
      (select ledger selector1113) ![0,1,2,3,4,0,5,6,7,8,0,9,10] ![11,0,12,13,0,0,14,15,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_10_5 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 5 :=
  use_cone map_10_5 allPaid node1113

theorem map_10_8 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 8
      (select ledger selector1125) ![0,1,2,3,4,5,6,7,0,8,0,9,10] ![11,0,12,13,0,0,14,15,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_10_8 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 8 :=
  use_cone map_10_8 allPaid node1125

theorem map_10_11 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 11
      (select ledger selector1145) ![0,1,2,3,4,5,6,7,8,9,0,0,10] ![11,0,12,13,0,0,14,15,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_10_11 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 11 :=
  use_cone map_10_11 allPaid node1145

theorem map_10_12 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 12
      (select ledger selector1146) ![0,1,2,3,4,5,6,7,8,9,0,10,0] ![11,0,12,13,0,0,14,15,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_10_12 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 12 :=
  use_cone map_10_12 allPaid node1146

theorem remainder_2 : remainder 2 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_2_1
  · exact closed_2_4
  · exact closed_2_5
  · exact closed_2_8
  · exact closed_2_11
  · exact closed_2_12

theorem remainder_10 : remainder 10 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_10_1
  · exact closed_10_4
  · exact closed_10_5
  · exact closed_10_8
  · exact closed_10_11
  · exact closed_10_12


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
