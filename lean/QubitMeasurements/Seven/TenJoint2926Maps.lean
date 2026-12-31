import QubitMeasurements.Seven.TenJoint2926Ops06
import QubitMeasurements.Seven.TenJoint2926

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_2 :
    MapOK source core hot Finset.univ 2
      (select ledger selector73) ![0,1,0,2,3,4,5,6,7,8,9,10] ![11,12,0,13,0,14,0,0,0,0,15,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2 :
    Scarce source core hot Finset.univ 2 :=
  use_cone map_2 allPaid node73

theorem map_4 :
    MapOK source core hot Finset.univ 4
      (select ledger selector163) ![0,1,2,3,0,4,5,6,7,8,9,10] ![11,12,0,13,0,14,0,0,0,0,15,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4 :
    Scarce source core hot Finset.univ 4 :=
  use_cone map_4 allPaid node163

theorem map_6 :
    MapOK source core hot Finset.univ 6
      (select ledger selector223) ![0,1,2,3,4,5,0,6,7,8,9,10] ![11,12,0,13,0,14,0,0,0,0,15,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6 :
    Scarce source core hot Finset.univ 6 :=
  use_cone map_6 allPaid node223

theorem map_7 :
    MapOK source core hot Finset.univ 7
      (select ledger selector268) ![0,1,2,3,4,5,6,0,7,8,9,10] ![11,12,0,13,0,14,0,0,0,0,15,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_7 :
    Scarce source core hot Finset.univ 7 :=
  use_cone map_7 allPaid node268

theorem map_8 :
    MapOK source core hot Finset.univ 8
      (select ledger selector518) ![0,1,2,3,4,5,6,7,0,8,9,10] ![11,12,0,13,0,14,0,0,0,0,15,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_8 :
    Scarce source core hot Finset.univ 8 :=
  use_cone map_8 allPaid node518

theorem map_11 :
    MapOK source core hot Finset.univ 11
      (select ledger selector788) ![0,1,2,3,4,5,6,7,8,9,10,0] ![11,12,0,13,0,14,0,0,0,0,15,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11 :
    Scarce source core hot Finset.univ 11 :=
  use_cone map_11 allPaid node788

theorem remainder : ∀ i ∈ core, Scarce source core hot Finset.univ i := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_2
  · exact closed_4
  · exact closed_6
  · exact closed_7
  · exact closed_8
  · exact closed_11

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
