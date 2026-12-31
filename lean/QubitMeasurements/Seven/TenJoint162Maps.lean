import QubitMeasurements.Seven.TenJoint162Ops03
import QubitMeasurements.Seven.TenJoint162

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint162
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_0 :
    MapOK source core hot Finset.univ 0
      (select ledger selector61) ![0,0,1,2,3,4,5,6,7,8,9,10,11,12] ![0,0,0,13,0,14,15,0,16,0,17,0,0,18] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0 :
    Scarce source core hot Finset.univ 0 :=
  use_cone map_0 allPaid node61

theorem map_1 :
    MapOK source core hot Finset.univ 1
      (select ledger selector105) ![0,0,1,2,3,4,5,6,7,8,9,10,11,12] ![0,0,0,13,0,14,15,0,16,0,17,0,0,18] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1 :
    Scarce source core hot Finset.univ 1 :=
  use_cone map_1 allPaid node105

theorem map_4 :
    MapOK source core hot Finset.univ 4
      (select ledger selector131) ![0,1,2,3,0,4,5,6,7,8,9,10,11,12] ![0,0,0,13,0,14,15,0,16,0,17,0,0,18] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4 :
    Scarce source core hot Finset.univ 4 :=
  use_cone map_4 allPaid node131

theorem map_7 :
    MapOK source core hot Finset.univ 7
      (select ledger selector188) ![0,1,2,3,4,5,6,0,7,8,9,10,11,12] ![0,0,0,13,0,14,15,0,16,0,17,0,0,18] 60 60 := by
  constructor <;> decide +kernel

theorem closed_7 :
    Scarce source core hot Finset.univ 7 :=
  use_cone map_7 allPaid node188

theorem map_9 :
    MapOK source core hot Finset.univ 9
      (select ledger selector450) ![0,1,2,3,4,5,6,7,8,0,9,10,11,12] ![0,0,0,13,0,14,15,0,16,0,17,0,0,18] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9 :
    Scarce source core hot Finset.univ 9 :=
  use_cone map_9 allPaid node450

theorem map_11 :
    MapOK source core hot Finset.univ 11
      (select ledger selector489) ![0,1,2,3,4,5,6,7,8,9,10,0,11,12] ![0,0,0,13,0,14,15,0,16,0,17,0,0,18] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11 :
    Scarce source core hot Finset.univ 11 :=
  use_cone map_11 allPaid node489

theorem remainder : ∀ i ∈ core, Scarce source core hot Finset.univ i := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_0
  · exact closed_1
  · exact closed_4
  · exact closed_7
  · exact closed_9
  · exact closed_11

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint162
