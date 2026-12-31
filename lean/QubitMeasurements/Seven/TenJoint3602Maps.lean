import QubitMeasurements.Seven.TenJoint3602Ops05
import QubitMeasurements.Seven.TenJoint3602

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_1 :
    MapOK source core hot Finset.univ 1
      (select ledger selector114) ![0,0,1,2,3,4,5,6,7,8,9,10] ![11,0,0,12,13,14,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1 :
    Scarce source core hot Finset.univ 1 :=
  use_cone map_1 allPaid node114

theorem map_2 :
    MapOK source core hot Finset.univ 2
      (select ledger selector304) ![0,1,0,2,3,4,5,6,7,8,9,10] ![11,0,0,12,13,14,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2 :
    Scarce source core hot Finset.univ 2 :=
  use_cone map_2 allPaid node304

theorem map_6 :
    MapOK source core hot Finset.univ 6
      (select ledger selector329) ![0,1,2,3,4,5,0,6,7,8,9,10] ![11,0,0,12,13,14,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6 :
    Scarce source core hot Finset.univ 6 :=
  use_cone map_6 allPaid node329

theorem map_7 :
    MapOK source core hot Finset.univ 7
      (select ledger selector541) ![0,1,2,3,4,5,6,0,7,8,9,10] ![11,0,0,12,13,14,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_7 :
    Scarce source core hot Finset.univ 7 :=
  use_cone map_7 allPaid node541

theorem map_8 :
    MapOK source core hot Finset.univ 8
      (select ledger selector566) ![0,1,2,3,4,5,6,7,0,8,9,10] ![11,0,0,12,13,14,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_8 :
    Scarce source core hot Finset.univ 8 :=
  use_cone map_8 allPaid node566

theorem map_10 :
    MapOK source core hot Finset.univ 10
      (select ledger selector720) ![0,1,2,3,4,5,6,7,8,9,0,10] ![11,0,0,12,13,14,0,0,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_10 :
    Scarce source core hot Finset.univ 10 :=
  use_cone map_10 allPaid node720

theorem branches : remainder := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_1
  · exact closed_2
  · exact closed_6
  · exact closed_7
  · exact closed_8
  · exact closed_10


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
