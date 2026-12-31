import QubitMeasurements.Seven.TenJoint864Ops02
import QubitMeasurements.Seven.TenJoint864

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint864
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_0 :
    MapOK source core hot Finset.univ 0
      (select ledger selector11) ![0,0,1,2,3,4,5,6,7,8,9,10,11] ![0,0,0,12,0,13,14,0,0,15,0,16,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0 :
    Scarce source core hot Finset.univ 0 :=
  use_cone map_0 allPaid node11

theorem map_2 :
    MapOK source core hot Finset.univ 2
      (select ledger selector86) ![0,1,0,2,3,4,5,6,7,8,9,10,11] ![0,0,0,12,0,13,14,0,0,15,0,16,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_2 :
    Scarce source core hot Finset.univ 2 :=
  use_cone map_2 allPaid node86

theorem map_4 :
    MapOK source core hot Finset.univ 4
      (select ledger selector99) ![0,1,2,3,0,4,5,6,7,8,9,10,11] ![0,0,0,12,0,13,14,0,0,15,0,16,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4 :
    Scarce source core hot Finset.univ 4 :=
  use_cone map_4 allPaid node99

theorem map_7 :
    MapOK source core hot Finset.univ 7
      (select ledger selector111) ![0,1,2,3,4,5,6,0,7,8,9,10,11] ![0,0,0,12,0,13,14,0,0,15,0,16,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_7 :
    Scarce source core hot Finset.univ 7 :=
  use_cone map_7 allPaid node111

theorem map_10 :
    MapOK source core hot Finset.univ 10
      (select ledger selector292) ![0,1,2,3,4,5,6,7,8,9,0,10,11] ![0,0,0,12,0,13,14,0,0,15,0,16,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_10 :
    Scarce source core hot Finset.univ 10 :=
  use_cone map_10 allPaid node292

theorem map_12 :
    MapOK source core hot Finset.univ 12
      (select ledger selector293) ![0,1,2,3,4,5,6,7,8,9,10,11,0] ![0,0,0,12,0,13,14,0,0,15,0,16,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_12 :
    Scarce source core hot Finset.univ 12 :=
  use_cone map_12 allPaid node293

theorem branches : remainder := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_0
  · exact closed_2
  · exact closed_4
  · exact closed_7
  · exact closed_10
  · exact closed_12


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint864
