import QubitMeasurements.Seven.TenJoint2745Ops03
import QubitMeasurements.Seven.TenJoint2745

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2745
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_3 :
    MapOK source core hot Finset.univ 3
      (select ledger selector20) ![0,1,2,0,3,4,5,6,7,8,9] ![10,11,12,0,0,0,13,14,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_3 :
    Scarce source core hot Finset.univ 3 :=
  use_cone map_3 allPaid node20

theorem map_4 :
    MapOK source core hot Finset.univ 4
      (select ledger selector211) ![0,1,2,3,0,4,5,6,7,8,9] ![10,11,12,0,0,0,13,14,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4 :
    Scarce source core hot Finset.univ 4 :=
  use_cone map_4 allPaid node211

theorem map_5 :
    MapOK source core hot Finset.univ 5
      (select ledger selector223) ![0,1,2,3,4,0,5,6,7,8,9] ![10,11,12,0,0,0,13,14,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5 :
    Scarce source core hot Finset.univ 5 :=
  use_cone map_5 allPaid node223

theorem map_8 :
    MapOK source core hot Finset.univ 8
      (select ledger selector238) ![0,1,2,3,4,5,6,7,0,8,9] ![10,11,12,0,0,0,13,14,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_8 :
    Scarce source core hot Finset.univ 8 :=
  use_cone map_8 allPaid node238

theorem map_9 :
    MapOK source core hot Finset.univ 9
      (select ledger selector395) ![0,1,2,3,4,5,6,7,8,0,9] ![10,11,12,0,0,0,13,14,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_9 :
    Scarce source core hot Finset.univ 9 :=
  use_cone map_9 allPaid node395

theorem map_10 :
    MapOK source core hot Finset.univ 10
      (select ledger selector407) ![0,1,2,3,4,5,6,7,8,9,0] ![10,11,12,0,0,0,13,14,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_10 :
    Scarce source core hot Finset.univ 10 :=
  use_cone map_10 allPaid node407

theorem remainder : ∀ i ∈ core, Scarce source core hot Finset.univ i := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_3
  · exact closed_4
  · exact closed_5
  · exact closed_8
  · exact closed_9
  · exact closed_10

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2745
