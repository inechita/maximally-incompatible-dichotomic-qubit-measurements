import QubitMeasurements.Seven.TenJoint1947AltOps01
import QubitMeasurements.Seven.TenJoint1947Alt

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_2 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 2
      (select ledger selector0) ![0,1,0,2,3,4,0,5,6,7,8] ![9,10,0,11,0,0,0,0,0,0,12] 300 60 := by
  constructor <;> decide +kernel

theorem closed_2 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 2 :=
  use_cone map_2 allPaid node0

theorem map_4 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 4
      (select ledger selector20) ![0,1,2,3,0,4,0,5,6,7,8] ![9,10,0,11,0,0,0,0,0,0,12] 540 60 := by
  constructor <;> decide +kernel

theorem closed_4 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 4 :=
  use_cone map_4 allPaid node20

theorem map_5 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 5
      (select ledger selector105) ![0,1,2,3,4,0,0,5,6,7,8] ![9,10,0,11,0,0,0,0,0,0,12] 420 60 := by
  constructor <;> decide +kernel

theorem closed_5 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 5 :=
  use_cone map_5 allPaid node105

theorem map_7 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 7
      (select ledger selector106) ![0,1,2,3,4,5,0,0,6,7,8] ![9,10,0,11,0,0,0,0,0,0,12] 300 60 := by
  constructor <;> decide +kernel

theorem closed_7 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 7 :=
  use_cone map_7 allPaid node106

theorem map_8 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 8
      (select ledger selector109) ![0,1,2,3,4,5,0,6,0,7,8] ![9,10,0,11,0,0,0,0,0,0,12] 300 60 := by
  constructor <;> decide +kernel

theorem closed_8 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 8 :=
  use_cone map_8 allPaid node109

theorem map_9 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 9
      (select ledger selector110) ![0,1,2,3,4,5,0,6,7,0,8] ![9,10,0,11,0,0,0,0,0,0,12] 720 60 := by
  constructor <;> decide +kernel

theorem closed_9 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 9 :=
  use_cone map_9 allPaid node110

def move4 : Fin 11 → Fin 10 := ![0,1,2,3,0,4,5,6,7,8,9]

theorem direct4 : Ready source (Finset.univ.erase 4) := by
  have hd : ∀ j a, (select ledger selector129).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ (Finset.univ : Finset (Fin 11)).erase 4, ∀ a b,
      component (select ledger selector129) a b (move4 j) =
        ((540 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node129 allPaid (w := deposit move4 w 540)
  refine carry h (deposit_nonneg h.pos move4 540) hd ?_
  intro a b
  exact deposit_sum hs move4 (by decide : 0 < (540 : ℕ)) (component source a b)
    (component (select ledger selector129) a b) (fun j hj => hm j hj a b)

theorem branches : remainder := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_2
  · exact closed_4
  · exact closed_5
  · exact closed_7
  · exact closed_8
  · exact closed_9


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
