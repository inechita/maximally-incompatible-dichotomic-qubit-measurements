import QubitMeasurements.Seven.TenJoint731Ops02
import QubitMeasurements.Seven.TenJoint731

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint731
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_0 :
    MapOK source core hot Finset.univ 0
      (select ledger selector11) ![0,0,1,2,3,4,5,6,7,8,9,10,11,12] ![0,0,13,0,14,0,0,0,15,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0 :
    Scarce source core hot Finset.univ 0 :=
  use_cone map_0 allPaid node11

theorem map_3 :
    MapOK source core hot Finset.univ 3
      (select ledger selector20) ![0,1,2,0,3,4,5,6,7,8,9,10,11,12] ![0,0,13,0,14,0,0,0,15,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_3 :
    Scarce source core hot Finset.univ 3 :=
  use_cone map_3 allPaid node20

theorem map_5 :
    MapOK source core hot Finset.univ 5
      (select ledger selector208) ![0,1,2,3,4,0,5,6,7,8,9,10,11,12] ![0,0,13,0,14,0,0,0,15,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5 :
    Scarce source core hot Finset.univ 5 :=
  use_cone map_5 allPaid node208

theorem map_6 :
    MapOK source core hot Finset.univ 6
      (select ledger selector209) ![0,1,2,3,4,5,0,6,7,8,9,10,11,12] ![0,0,13,0,14,0,0,0,15,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6 :
    Scarce source core hot Finset.univ 6 :=
  use_cone map_6 allPaid node209

theorem map_11 :
    MapOK source core hot Finset.univ 11
      (select ledger selector222) ![0,1,2,3,4,5,6,7,8,9,10,0,11,12] ![0,0,13,0,14,0,0,0,15,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11 :
    Scarce source core hot Finset.univ 11 :=
  use_cone map_11 allPaid node222

theorem map_12 :
    MapOK source core hot Finset.univ 12
      (select ledger selector291) ![0,1,2,3,4,5,6,7,8,9,10,11,0,12] ![0,0,13,0,14,0,0,0,15,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_12 :
    Scarce source core hot Finset.univ 12 :=
  use_cone map_12 allPaid node291

theorem branches : remainder := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_0
  · exact closed_3
  · exact closed_5
  · exact closed_6
  · exact closed_11
  · exact closed_12


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint731
