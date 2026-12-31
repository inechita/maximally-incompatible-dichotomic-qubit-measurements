import QubitMeasurements.Seven.TenJoint152Ops04
import QubitMeasurements.Seven.TenJoint152

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_0_1 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 1
      (select ledger selector100) ![0,0,0,1,2,3,4,5,6,7,8,9,10] ![0,0,11,12,0,0,0,0,0,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_1 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 1 :=
  use_cone map_0_1 allPaid node100

theorem map_0_4 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 4
      (select ledger selector101) ![0,0,1,2,0,3,4,5,6,7,8,9,10] ![0,0,11,12,0,0,0,0,0,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_4 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 4 :=
  use_cone map_0_4 allPaid node101

theorem map_0_5 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 5
      (select ledger selector102) ![0,0,1,2,3,0,4,5,6,7,8,9,10] ![0,0,11,12,0,0,0,0,0,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_5 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 5 :=
  use_cone map_0_5 allPaid node102

theorem map_0_6 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 6
      (select ledger selector107) ![0,0,1,2,3,4,0,5,6,7,8,9,10] ![0,0,11,12,0,0,0,0,0,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_6 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 6 :=
  use_cone map_0_6 allPaid node107

theorem map_0_10 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 10
      (select ledger selector108) ![0,0,1,2,3,4,5,6,7,8,0,9,10] ![0,0,11,12,0,0,0,0,0,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_10 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 10 :=
  use_cone map_0_10 allPaid node108

theorem map_0_12 :
    MapOK source core (hot.erase 0) (Finset.univ.erase 0) 12
      (select ledger selector465) ![0,0,1,2,3,4,5,6,7,8,9,10,0] ![0,0,11,12,0,0,0,0,0,0,0,13,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0_12 :
    Scarce source core (hot.erase 0) (Finset.univ.erase 0) 12 :=
  use_cone map_0_12 allPaid node465

theorem map_11_1 :
    MapOK source core (hot.erase 11) (Finset.univ.erase 11) 1
      (select ledger selector466) ![0,0,1,2,3,4,5,6,7,8,9,0,10] ![11,0,12,13,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_1 :
    Scarce source core (hot.erase 11) (Finset.univ.erase 11) 1 :=
  use_cone map_11_1 allPaid node466

theorem map_11_4 :
    MapOK source core (hot.erase 11) (Finset.univ.erase 11) 4
      (select ledger selector467) ![0,1,2,3,0,4,5,6,7,8,9,0,10] ![11,0,12,13,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_4 :
    Scarce source core (hot.erase 11) (Finset.univ.erase 11) 4 :=
  use_cone map_11_4 allPaid node467

theorem map_11_5 :
    MapOK source core (hot.erase 11) (Finset.univ.erase 11) 5
      (select ledger selector468) ![0,1,2,3,4,0,5,6,7,8,9,0,10] ![11,0,12,13,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_5 :
    Scarce source core (hot.erase 11) (Finset.univ.erase 11) 5 :=
  use_cone map_11_5 allPaid node468

theorem map_11_6 :
    MapOK source core (hot.erase 11) (Finset.univ.erase 11) 6
      (select ledger selector469) ![0,1,2,3,4,5,0,6,7,8,9,0,10] ![11,0,12,13,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_6 :
    Scarce source core (hot.erase 11) (Finset.univ.erase 11) 6 :=
  use_cone map_11_6 allPaid node469

theorem map_11_10 :
    MapOK source core (hot.erase 11) (Finset.univ.erase 11) 10
      (select ledger selector470) ![0,1,2,3,4,5,6,7,8,9,0,0,10] ![11,0,12,13,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_10 :
    Scarce source core (hot.erase 11) (Finset.univ.erase 11) 10 :=
  use_cone map_11_10 allPaid node470

theorem map_11_12 :
    MapOK source core (hot.erase 11) (Finset.univ.erase 11) 12
      (select ledger selector499) ![0,1,2,3,4,5,6,7,8,9,10,0,0] ![11,0,12,13,0,0,0,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_12 :
    Scarce source core (hot.erase 11) (Finset.univ.erase 11) 12 :=
  use_cone map_11_12 allPaid node499

theorem remainder_0 : remainder 0 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_0_1
  · exact closed_0_4
  · exact closed_0_5
  · exact closed_0_6
  · exact closed_0_10
  · exact closed_0_12

theorem remainder_11 : remainder 11 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_11_1
  · exact closed_11_4
  · exact closed_11_5
  · exact closed_11_6
  · exact closed_11_10
  · exact closed_11_12


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
