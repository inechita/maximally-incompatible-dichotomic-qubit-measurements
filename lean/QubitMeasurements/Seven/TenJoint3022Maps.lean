import QubitMeasurements.Seven.TenJoint3022Ops02
import QubitMeasurements.Seven.TenJoint3022

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3022
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_0 :
    MapOK source core hot Finset.univ 0
      (select ledger selector16) ![0,0,1,2,3,4,5,6,7,8,9,10,11,12] ![0,0,13,14,0,0,0,0,0,0,15,0,16,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_0 :
    Scarce source core hot Finset.univ 0 :=
  use_cone map_0 allPaid node16

theorem map_1 :
    MapOK source core hot Finset.univ 1
      (select ledger selector35) ![0,0,1,2,3,4,5,6,7,8,9,10,11,12] ![0,0,13,14,0,0,0,0,0,0,15,0,16,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1 :
    Scarce source core hot Finset.univ 1 :=
  use_cone map_1 allPaid node35

theorem map_4 :
    MapOK source core hot Finset.univ 4
      (select ledger selector105) ![0,1,2,3,0,4,5,6,7,8,9,10,11,12] ![0,0,13,14,0,0,0,0,0,0,15,0,16,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4 :
    Scarce source core hot Finset.univ 4 :=
  use_cone map_4 allPaid node105

theorem map_6 :
    MapOK source core hot Finset.univ 6
      (select ledger selector120) ![0,1,2,3,4,5,0,6,7,8,9,10,11,12] ![0,0,13,14,0,0,0,0,0,0,15,0,16,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6 :
    Scarce source core hot Finset.univ 6 :=
  use_cone map_6 allPaid node120

theorem map_8 :
    MapOK source core hot Finset.univ 8
      (select ledger selector135) ![0,1,2,3,4,5,6,7,0,8,9,10,11,12] ![0,0,13,14,0,0,0,0,0,0,15,0,16,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_8 :
    Scarce source core hot Finset.univ 8 :=
  use_cone map_8 allPaid node135

theorem map_11 :
    MapOK source core hot Finset.univ 11
      (select ledger selector385) ![0,1,2,3,4,5,6,7,8,9,10,0,11,12] ![0,0,13,14,0,0,0,0,0,0,15,0,16,17] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11 :
    Scarce source core hot Finset.univ 11 :=
  use_cone map_11 allPaid node385

theorem remainder : ∀ i ∈ core, Scarce source core hot Finset.univ i := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_0
  · exact closed_1
  · exact closed_4
  · exact closed_6
  · exact closed_8
  · exact closed_11

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3022
