import QubitMeasurements.Seven.TenJoint176Ops01
import QubitMeasurements.Seven.TenJoint176

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint176
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_4 :
    MapOK source core hot Finset.univ 4
      (select ledger selector18) ![0,1,2,3,0,4,5,6,7,8,9,10,11,12,13] ![14,15,16,17,0,0,0,0,18,0,0,0,0,0,19] 60 60 := by
  constructor <;> decide +kernel

theorem closed_4 :
    Scarce source core hot Finset.univ 4 :=
  use_cone map_4 allPaid node18

theorem map_5 :
    MapOK source core hot Finset.univ 5
      (select ledger selector31) ![0,1,2,3,4,0,5,6,7,8,9,10,11,12,13] ![14,15,16,17,0,0,0,0,18,0,0,0,0,0,19] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5 :
    Scarce source core hot Finset.univ 5 :=
  use_cone map_5 allPaid node31

theorem map_6 :
    MapOK source core hot Finset.univ 6
      (select ledger selector40) ![0,1,2,3,4,5,0,6,7,8,9,10,11,12,13] ![14,15,16,17,0,0,0,0,18,0,0,0,0,0,19] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6 :
    Scarce source core hot Finset.univ 6 :=
  use_cone map_6 allPaid node40

theorem map_7 :
    MapOK source core hot Finset.univ 7
      (select ledger selector127) ![0,1,2,3,4,5,6,0,7,8,9,10,11,12,13] ![14,15,16,17,0,0,0,0,18,0,0,0,0,0,19] 60 60 := by
  constructor <;> decide +kernel

theorem closed_7 :
    Scarce source core hot Finset.univ 7 :=
  use_cone map_7 allPaid node127

theorem map_11 :
    MapOK source core hot Finset.univ 11
      (select ledger selector134) ![0,1,2,3,4,5,6,7,8,9,10,0,11,12,13] ![14,15,16,17,0,0,0,0,18,0,0,0,0,0,19] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11 :
    Scarce source core hot Finset.univ 11 :=
  use_cone map_11 allPaid node134

theorem map_13 :
    MapOK source core hot Finset.univ 13
      (select ledger selector230) ![0,1,2,3,4,5,6,7,8,9,10,11,12,0,13] ![14,15,16,17,0,0,0,0,18,0,0,0,0,0,19] 60 60 := by
  constructor <;> decide +kernel

theorem closed_13 :
    Scarce source core hot Finset.univ 13 :=
  use_cone map_13 allPaid node230

theorem branches : remainder := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_4
  · exact closed_5
  · exact closed_6
  · exact closed_7
  · exact closed_11
  · exact closed_13


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint176
