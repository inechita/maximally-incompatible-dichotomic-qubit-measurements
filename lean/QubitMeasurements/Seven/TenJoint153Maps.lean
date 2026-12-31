import QubitMeasurements.Seven.TenJoint153Ops08
import QubitMeasurements.Seven.TenJoint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_0 :
    MapOK source core hot Finset.univ 0
      (select ledger selector79) ![0,0,1,2,3,4,5,6,7,8,9,10] ![0,11,0,12,13,14,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0 :
    Scarce source core hot Finset.univ 0 :=
  use_cone map_0 allPaid node79

theorem map_2 :
    MapOK source core hot Finset.univ 2
      (select ledger selector92) ![0,1,0,2,3,4,5,6,7,8,9,10] ![0,11,0,12,13,14,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2 :
    Scarce source core hot Finset.univ 2 :=
  use_cone map_2 allPaid node92

theorem map_6 :
    MapOK source core hot Finset.univ 6
      (select ledger selector93) ![0,1,2,3,4,5,0,6,7,8,9,10] ![0,11,0,12,13,14,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6 :
    Scarce source core hot Finset.univ 6 :=
  use_cone map_6 allPaid node93

theorem map_7 :
    MapOK source core hot Finset.univ 7
      (select ledger selector228) ![0,1,2,3,4,5,6,0,7,8,9,10] ![0,11,0,12,13,14,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_7 :
    Scarce source core hot Finset.univ 7 :=
  use_cone map_7 allPaid node228

theorem map_8 :
    MapOK source core hot Finset.univ 8
      (select ledger selector497) ![0,1,2,3,4,5,6,7,0,8,9,10] ![0,11,0,12,13,14,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_8 :
    Scarce source core hot Finset.univ 8 :=
  use_cone map_8 allPaid node497

theorem map_9 :
    MapOK source core hot Finset.univ 9
      (select ledger selector509) ![0,1,2,3,4,5,6,7,8,0,9,10] ![0,11,0,12,13,14,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9 :
    Scarce source core hot Finset.univ 9 :=
  use_cone map_9 allPaid node509

theorem remainder : ∀ i ∈ core, Scarce source core hot Finset.univ i := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_0
  · exact closed_2
  · exact closed_6
  · exact closed_7
  · exact closed_8
  · exact closed_9

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153
