import QubitMeasurements.Seven.TenJoint1400Ops03
import QubitMeasurements.Seven.TenJoint1400

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1400
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_1_0 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 0
      (select ledger selector109) ![0,0,0,1,2,3,4,5,6,7,8,9] ![0,0,10,0,11,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_0 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 0 :=
  use_cone map_1_0 allPaid node109

theorem map_1_3 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 3
      (select ledger selector137) ![0,0,1,0,2,3,4,5,6,7,8,9] ![0,0,10,0,11,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_3 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 3 :=
  use_cone map_1_3 allPaid node137

theorem map_1_5 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 5
      (select ledger selector155) ![0,0,1,2,3,0,4,5,6,7,8,9] ![0,0,10,0,11,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_5 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 5 :=
  use_cone map_1_5 allPaid node155

theorem map_1_6 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 6
      (select ledger selector316) ![0,0,1,2,3,4,0,5,6,7,8,9] ![0,0,10,0,11,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_6 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 6 :=
  use_cone map_1_6 allPaid node316

theorem map_1_9 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 9
      (select ledger selector355) ![0,0,1,2,3,4,5,6,7,0,8,9] ![0,0,10,0,11,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_9 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 9 :=
  use_cone map_1_9 allPaid node355

theorem map_1_10 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 10
      (select ledger selector428) ![0,0,1,2,3,4,5,6,7,8,0,9] ![0,0,10,0,11,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1_10 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 10 :=
  use_cone map_1_10 allPaid node428

theorem map_4_0 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 0
      (select ledger selector429) ![0,0,1,2,0,3,4,5,6,7,8,9] ![0,10,11,0,0,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_0 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 0 :=
  use_cone map_4_0 allPaid node429

theorem map_4_3 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 3
      (select ledger selector430) ![0,1,2,0,0,3,4,5,6,7,8,9] ![0,10,11,0,0,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_3 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 3 :=
  use_cone map_4_3 allPaid node430

theorem map_4_5 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 5
      (select ledger selector431) ![0,1,2,3,0,0,4,5,6,7,8,9] ![0,10,11,0,0,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_5 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 5 :=
  use_cone map_4_5 allPaid node431

theorem map_4_6 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 6
      (select ledger selector432) ![0,1,2,3,0,4,0,5,6,7,8,9] ![0,10,11,0,0,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_6 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 6 :=
  use_cone map_4_6 allPaid node432

theorem map_4_9 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 9
      (select ledger selector433) ![0,1,2,3,0,4,5,6,7,0,8,9] ![0,10,11,0,0,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_9 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 9 :=
  use_cone map_4_9 allPaid node433

theorem map_4_10 :
    MapOK source core (hot.erase 4) (Finset.univ.erase 4) 10
      (select ledger selector434) ![0,1,2,3,0,4,5,6,7,8,0,9] ![0,10,11,0,0,0,0,12,13,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4_10 :
    Scarce source core (hot.erase 4) (Finset.univ.erase 4) 10 :=
  use_cone map_4_10 allPaid node434

theorem remainder_1 : remainder 1 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_1_0
  · exact closed_1_3
  · exact closed_1_5
  · exact closed_1_6
  · exact closed_1_9
  · exact closed_1_10

theorem remainder_4 : remainder 4 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_4_0
  · exact closed_4_3
  · exact closed_4_5
  · exact closed_4_6
  · exact closed_4_9
  · exact closed_4_10


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1400
