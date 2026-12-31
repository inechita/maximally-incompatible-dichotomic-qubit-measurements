import QubitMeasurements.Seven.TenJoint172Ops02
import QubitMeasurements.Seven.TenJoint172

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint172
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_1 :
    MapOK source core hot Finset.univ 1
      (select ledger selector41) ![0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ![15,0,16,17,0,0,0,0,0,0,0,0,18,19,20,21] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1 :
    Scarce source core hot Finset.univ 1 :=
  use_cone map_1 allPaid node41

theorem map_4 :
    MapOK source core hot Finset.univ 4
      (select ledger selector69) ![0,1,2,3,0,4,5,6,7,8,9,10,11,12,13,14] ![15,0,16,17,0,0,0,0,0,0,0,0,18,19,20,21] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4 :
    Scarce source core hot Finset.univ 4 :=
  use_cone map_4 allPaid node69

theorem map_5 :
    MapOK source core hot Finset.univ 5
      (select ledger selector78) ![0,1,2,3,4,0,5,6,7,8,9,10,11,12,13,14] ![15,0,16,17,0,0,0,0,0,0,0,0,18,19,20,21] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5 :
    Scarce source core hot Finset.univ 5 :=
  use_cone map_5 allPaid node78

theorem map_8 :
    MapOK source core hot Finset.univ 8
      (select ledger selector103) ![0,1,2,3,4,5,6,7,0,8,9,10,11,12,13,14] ![15,0,16,17,0,0,0,0,0,0,0,0,18,19,20,21] 60 60 := by
  constructor <;> decide +kernel

theorem closed_8 :
    Scarce source core hot Finset.univ 8 :=
  use_cone map_8 allPaid node103

theorem map_10 :
    MapOK source core hot Finset.univ 10
      (select ledger selector238) ![0,1,2,3,4,5,6,7,8,9,0,10,11,12,13,14] ![15,0,16,17,0,0,0,0,0,0,0,0,18,19,20,21] 60 60 := by
  constructor <;> decide +kernel

theorem closed_10 :
    Scarce source core hot Finset.univ 10 :=
  use_cone map_10 allPaid node238

theorem map_11 :
    MapOK source core hot Finset.univ 11
      (select ledger selector287) ![0,1,2,3,4,5,6,7,8,9,10,0,11,12,13,14] ![15,0,16,17,0,0,0,0,0,0,0,0,18,19,20,21] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11 :
    Scarce source core hot Finset.univ 11 :=
  use_cone map_11 allPaid node287

theorem branches : remainder := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_1
  · exact closed_4
  · exact closed_5
  · exact closed_8
  · exact closed_10
  · exact closed_11


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint172
