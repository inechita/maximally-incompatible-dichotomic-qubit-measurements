import QubitMeasurements.Seven.TenJoint720Ops09
import QubitMeasurements.Seven.TenJoint720

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_3 :
    MapOK source core hot Finset.univ 3
      (select ledger selector24) ![0,1,2,0,3,4,5,6,7,8,9] ![10,11,12,0,0,13,14,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_3 :
    Scarce source core hot Finset.univ 3 :=
  use_cone map_3 allPaid node24

theorem map_4 :
    MapOK source core hot Finset.univ 4
      (select ledger selector58) ![0,1,2,3,0,4,5,6,7,8,9] ![10,11,12,0,0,13,14,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4 :
    Scarce source core hot Finset.univ 4 :=
  use_cone map_4 allPaid node58

theorem map_7 :
    MapOK source core hot Finset.univ 7
      (select ledger selector656) ![0,1,2,3,4,5,6,0,7,8,9] ![10,11,12,0,0,13,14,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_7 :
    Scarce source core hot Finset.univ 7 :=
  use_cone map_7 allPaid node656

theorem map_8 :
    MapOK source core hot Finset.univ 8
      (select ledger selector657) ![0,1,2,3,4,5,6,7,0,8,9] ![10,11,12,0,0,13,14,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_8 :
    Scarce source core hot Finset.univ 8 :=
  use_cone map_8 allPaid node657

theorem map_9 :
    MapOK source core hot Finset.univ 9
      (select ledger selector1066) ![0,1,2,3,4,5,6,7,8,0,9] ![10,11,12,0,0,13,14,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9 :
    Scarce source core hot Finset.univ 9 :=
  use_cone map_9 allPaid node1066

theorem map_10 :
    MapOK source core hot Finset.univ 10
      (select ledger selector1067) ![0,1,2,3,4,5,6,7,8,9,0] ![10,11,12,0,0,13,14,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_10 :
    Scarce source core hot Finset.univ 10 :=
  use_cone map_10 allPaid node1067

theorem branches : remainder := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_3
  · exact closed_4
  · exact closed_7
  · exact closed_8
  · exact closed_9
  · exact closed_10


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
