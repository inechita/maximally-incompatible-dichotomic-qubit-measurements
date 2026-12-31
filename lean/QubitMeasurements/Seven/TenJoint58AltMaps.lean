import QubitMeasurements.Seven.TenJoint58AltOps00
import QubitMeasurements.Seven.TenJoint58Alt

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_1x9_3 :
    MapOK source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 3
      (select ledger selector0) ![0,0,1,0,2,3,4,5,6,0,7,8,9] ![10,0,11,0,0,12,0,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x9_3 :
    Scarce source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 3 :=
  use_cone map_1x9_3 allPaid node0

theorem map_1x9_4 :
    MapOK source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 4
      (select ledger selector1) ![0,0,1,2,0,3,4,5,6,0,7,8,9] ![10,0,11,0,0,12,0,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x9_4 :
    Scarce source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 4 :=
  use_cone map_1x9_4 allPaid node1

theorem map_1x9_6 :
    MapOK source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 6
      (select ledger selector2) ![0,0,1,2,3,4,0,5,6,0,7,8,9] ![10,0,11,0,0,12,0,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x9_6 :
    Scarce source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 6 :=
  use_cone map_1x9_6 allPaid node2

theorem map_1x9_7 :
    MapOK source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 7
      (select ledger selector3) ![0,0,1,2,3,4,5,0,6,0,7,8,9] ![10,0,11,0,0,12,0,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x9_7 :
    Scarce source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 7 :=
  use_cone map_1x9_7 allPaid node3

theorem map_1x9_10 :
    MapOK source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 10
      (select ledger selector4) ![0,0,1,2,3,4,5,6,7,0,0,8,9] ![10,0,11,0,0,12,0,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x9_10 :
    Scarce source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 10 :=
  use_cone map_1x9_10 allPaid node4

theorem map_1x9_12 :
    MapOK source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 12
      (select ledger selector5) ![0,0,1,2,3,4,5,6,7,0,8,9,0] ![10,0,11,0,0,12,0,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_1x9_12 :
    Scarce source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) 12 :=
  use_cone map_1x9_12 allPaid node5

theorem map_5_3 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 3
      (select ledger selector6) ![0,1,2,0,3,0,4,5,6,7,8,9,10] ![11,12,13,0,0,0,0,0,14,15,0,0,0] 240 60 := by
  constructor <;> decide +kernel

theorem closed_5_3 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 3 :=
  use_cone map_5_3 allPaid node6

theorem map_5_4 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 4
      (select ledger selector7) ![0,1,2,3,0,0,4,5,6,7,8,9,10] ![11,12,13,0,0,0,0,0,14,15,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5_4 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 4 :=
  use_cone map_5_4 allPaid node7

theorem map_5_6 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 6
      (select ledger selector8) ![0,1,2,3,4,0,0,5,6,7,8,9,10] ![11,12,13,0,0,0,0,0,14,15,0,0,0] 240 60 := by
  constructor <;> decide +kernel

theorem closed_5_6 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 6 :=
  use_cone map_5_6 allPaid node8

theorem map_5_7 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 7
      (select ledger selector9) ![0,1,2,3,4,0,5,0,6,7,8,9,10] ![11,12,13,0,0,0,0,0,14,15,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5_7 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 7 :=
  use_cone map_5_7 allPaid node9

theorem map_5_10 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 10
      (select ledger selector10) ![0,1,2,3,4,0,5,6,7,8,0,9,10] ![11,12,13,0,0,0,0,0,14,15,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_5_10 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 10 :=
  use_cone map_5_10 allPaid node10

theorem map_5_12 :
    MapOK source core (hot.erase 5) (Finset.univ.erase 5) 12
      (select ledger selector11) ![0,1,2,3,4,0,5,6,7,8,9,10,0] ![11,12,13,0,0,0,0,0,14,15,0,0,0] 720 60 := by
  constructor <;> decide +kernel

theorem closed_5_12 :
    Scarce source core (hot.erase 5) (Finset.univ.erase 5) 12 :=
  use_cone map_5_12 allPaid node11

def directMap : Fin 13 → Fin 11 := ![0,0,1,0,2,3,4,5,6,7,8,9,10]

theorem direct : Ready source ((Finset.univ.erase 1).erase 3) := by
  have hd : ∀ j a, (select ledger selector15).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ (((Finset.univ : Finset (Fin 13)).erase 1).erase 3), ∀ a b,
      component (select ledger selector15) a b (directMap j) =
        ((480 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node15 allPaid (w := deposit directMap w 480)
  refine carry h (deposit_nonneg h.pos directMap 480) hd ?_
  intro a b
  exact deposit_sum hs directMap (by decide : 0 < (480 : ℕ)) (component source a b)
    (component (select ledger selector15) a b) (fun j hj => hm j hj a b)

theorem ready_1x9 : Ready source ((Finset.univ.erase 1).erase 9) := by
  have hp : ∀ i ∈ (((Finset.univ : Finset (Fin 13)).erase 1).erase 9),
      Grant (paidRow i) source (band core ((hot.erase 1).erase 9) i) := by decide +kernel
  have hb : ∀ i ∈ core, Scarce source core ((hot.erase 1).erase 9) ((Finset.univ.erase 1).erase 9) i := by
    intro i hi
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_1x9_3
    · exact closed_1x9_4
    · exact closed_1x9_6
    · exact closed_1x9_7
    · exact closed_1x9_10
    · exact closed_1x9_12
  intro x w hex hgap hs
  exact solve (C := core) (D := ((hot.erase 1).erase 9)) body (by decide +kernel) (by decide +kernel)
    (fun i hi => ⟨_,hp i hi⟩) hb hex hgap hs

theorem ready_5 : Ready source (Finset.univ.erase 5) := by
  have hp : ∀ i ∈ ((Finset.univ : Finset (Fin 13)).erase 5),
      Grant (paidRow i) source (band core (hot.erase 5) i) := by decide +kernel
  have hb : ∀ i ∈ core, Scarce source core (hot.erase 5) (Finset.univ.erase 5) i := by
    intro i hi
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_5_3
    · exact closed_5_4
    · exact closed_5_6
    · exact closed_5_7
    · exact closed_5_10
    · exact closed_5_12
  intro x w hex hgap hs
  exact solve (C := core) (D := (hot.erase 5)) body (by decide +kernel) (by decide +kernel)
    (fun i hi => ⟨_,hp i hi⟩) hb hex hgap hs


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
