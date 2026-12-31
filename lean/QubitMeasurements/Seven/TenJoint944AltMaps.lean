import QubitMeasurements.Seven.TenJoint944AltOps00
import QubitMeasurements.Seven.TenJoint944Alt

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint944Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_2x3_1 :
    MapOK source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 1
      (select ledger selector0) ![0,0,0,0,1,2,3,4,5,6,7,8] ![9,0,0,0,0,10,11,0,0,0,12,0] 720 60 := by
  constructor <;> decide +kernel

theorem closed_2x3_1 :
    Scarce source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 1 :=
  use_cone map_2x3_1 allPaid node0

theorem map_2x3_4 :
    MapOK source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 4
      (select ledger selector1) ![0,1,0,0,0,2,3,4,5,6,7,8] ![9,0,0,0,0,10,11,0,0,0,12,0] 480 60 := by
  constructor <;> decide +kernel

theorem closed_2x3_4 :
    Scarce source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 4 :=
  use_cone map_2x3_4 allPaid node1

theorem map_2x3_7 :
    MapOK source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 7
      (select ledger selector2) ![0,1,0,0,2,3,4,0,5,6,7,8] ![9,0,0,0,0,10,11,0,0,0,12,0] 1200 60 := by
  constructor <;> decide +kernel

theorem closed_2x3_7 :
    Scarce source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 7 :=
  use_cone map_2x3_7 allPaid node2

theorem map_2x3_8 :
    MapOK source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 8
      (select ledger selector3) ![0,1,0,0,2,3,4,5,0,6,7,8] ![9,0,0,0,0,10,11,0,0,0,12,0] 240 60 := by
  constructor <;> decide +kernel

theorem closed_2x3_8 :
    Scarce source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 8 :=
  use_cone map_2x3_8 allPaid node3

theorem map_2x3_9 :
    MapOK source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 9
      (select ledger selector4) ![0,1,0,0,2,3,4,5,6,0,7,8] ![9,0,0,0,0,10,11,0,0,0,12,0] 720 60 := by
  constructor <;> decide +kernel

theorem closed_2x3_9 :
    Scarce source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 9 :=
  use_cone map_2x3_9 allPaid node4

theorem map_2x3_11 :
    MapOK source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 11
      (select ledger selector7) ![0,1,0,0,2,3,4,5,6,7,8,0] ![9,0,0,0,0,10,11,0,0,0,12,0] 480 60 := by
  constructor <;> decide +kernel

theorem closed_2x3_11 :
    Scarce source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) 11 :=
  use_cone map_2x3_11 allPaid node7

theorem map_2x6_1 :
    MapOK source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 1
      (select ledger selector8) ![0,0,0,1,2,3,0,4,5,6,7,8] ![9,0,0,10,0,11,0,0,0,0,12,0] 720 60 := by
  constructor <;> decide +kernel

theorem closed_2x6_1 :
    Scarce source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 1 :=
  use_cone map_2x6_1 allPaid node8

theorem map_2x6_4 :
    MapOK source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 4
      (select ledger selector9) ![0,1,0,2,0,3,0,4,5,6,7,8] ![9,0,0,10,0,11,0,0,0,0,12,0] 480 60 := by
  constructor <;> decide +kernel

theorem closed_2x6_4 :
    Scarce source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 4 :=
  use_cone map_2x6_4 allPaid node9

theorem map_2x6_7 :
    MapOK source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 7
      (select ledger selector10) ![0,1,0,2,3,4,0,0,5,6,7,8] ![9,0,0,10,0,11,0,0,0,0,12,0] 360 60 := by
  constructor <;> decide +kernel

theorem closed_2x6_7 :
    Scarce source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 7 :=
  use_cone map_2x6_7 allPaid node10

theorem map_2x6_8 :
    MapOK source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 8
      (select ledger selector11) ![0,1,0,2,3,4,0,5,0,6,7,8] ![9,0,0,10,0,11,0,0,0,0,12,0] 240 60 := by
  constructor <;> decide +kernel

theorem closed_2x6_8 :
    Scarce source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 8 :=
  use_cone map_2x6_8 allPaid node11

theorem map_2x6_9 :
    MapOK source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 9
      (select ledger selector12) ![0,1,0,2,3,4,0,5,6,0,7,8] ![9,0,0,10,0,11,0,0,0,0,12,0] 960 60 := by
  constructor <;> decide +kernel

theorem closed_2x6_9 :
    Scarce source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 9 :=
  use_cone map_2x6_9 allPaid node12

theorem map_2x6_11 :
    MapOK source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 11
      (select ledger selector15) ![0,1,0,2,3,4,0,5,6,7,8,0] ![9,0,0,10,0,11,0,0,0,0,12,0] 840 60 := by
  constructor <;> decide +kernel

theorem closed_2x6_11 :
    Scarce source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) 11 :=
  use_cone map_2x6_11 allPaid node15

theorem map_3x5_1 :
    MapOK source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 1
      (select ledger selector16) ![0,0,1,0,2,0,3,4,5,6,7,8] ![9,0,10,0,0,0,11,0,0,0,12,0] 240 60 := by
  constructor <;> decide +kernel

theorem closed_3x5_1 :
    Scarce source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 1 :=
  use_cone map_3x5_1 allPaid node16

theorem map_3x5_4 :
    MapOK source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 4
      (select ledger selector17) ![0,1,2,0,0,0,3,4,5,6,7,8] ![9,0,10,0,0,0,11,0,0,0,12,0] 360 60 := by
  constructor <;> decide +kernel

theorem closed_3x5_4 :
    Scarce source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 4 :=
  use_cone map_3x5_4 allPaid node17

theorem map_3x5_7 :
    MapOK source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 7
      (select ledger selector18) ![0,1,2,0,3,0,4,0,5,6,7,8] ![9,0,10,0,0,0,11,0,0,0,12,0] 240 60 := by
  constructor <;> decide +kernel

theorem closed_3x5_7 :
    Scarce source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 7 :=
  use_cone map_3x5_7 allPaid node18

theorem map_3x5_8 :
    MapOK source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 8
      (select ledger selector19) ![0,1,2,0,3,0,4,5,0,6,7,8] ![9,0,10,0,0,0,11,0,0,0,12,0] 360 60 := by
  constructor <;> decide +kernel

theorem closed_3x5_8 :
    Scarce source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 8 :=
  use_cone map_3x5_8 allPaid node19

theorem map_3x5_9 :
    MapOK source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 9
      (select ledger selector20) ![0,1,2,0,3,0,4,5,6,0,7,8] ![9,0,10,0,0,0,11,0,0,0,12,0] 1200 60 := by
  constructor <;> decide +kernel

theorem closed_3x5_9 :
    Scarce source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 9 :=
  use_cone map_3x5_9 allPaid node20

theorem map_3x5_11 :
    MapOK source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 11
      (select ledger selector21) ![0,1,2,0,3,0,4,5,6,7,8,0] ![9,0,10,0,0,0,11,0,0,0,12,0] 840 60 := by
  constructor <;> decide +kernel

theorem closed_3x5_11 :
    Scarce source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) 11 :=
  use_cone map_3x5_11 allPaid node21

def directMap : Fin 12 → Fin 10 := ![0,0,0,1,2,3,4,5,6,7,8,9]

theorem direct : Ready source ((Finset.univ.erase 2).erase 1) := by
  have hd : ∀ j a, (select ledger selector22).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ (((Finset.univ : Finset (Fin 12)).erase 2).erase 1), ∀ a b,
      component (select ledger selector22) a b (directMap j) =
        ((240 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node22 allPaid (w := deposit directMap w 240)
  refine carry h (deposit_nonneg h.pos directMap 240) hd ?_
  intro a b
  exact deposit_sum hs directMap (by decide : 0 < (240 : ℕ)) (component source a b)
    (component (select ledger selector22) a b) (fun j hj => hm j hj a b)

theorem ready_2x3 : Ready source ((Finset.univ.erase 2).erase 3) := by
  have hp : ∀ i ∈ (((Finset.univ : Finset (Fin 12)).erase 2).erase 3),
      Grant (paidRow i) source (band core ((hot.erase 2).erase 3) i) := by decide +kernel
  have hb : ∀ i ∈ core, Scarce source core ((hot.erase 2).erase 3) ((Finset.univ.erase 2).erase 3) i := by
    intro i hi
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_2x3_1
    · exact closed_2x3_4
    · exact closed_2x3_7
    · exact closed_2x3_8
    · exact closed_2x3_9
    · exact closed_2x3_11
  intro x w hex hgap hs
  exact solve (C := core) (D := ((hot.erase 2).erase 3)) body (by decide +kernel) (by decide +kernel)
    (fun i hi => ⟨_,hp i hi⟩) hb hex hgap hs

theorem ready_2x6 : Ready source ((Finset.univ.erase 2).erase 6) := by
  have hp : ∀ i ∈ (((Finset.univ : Finset (Fin 12)).erase 2).erase 6),
      Grant (paidRow i) source (band core ((hot.erase 2).erase 6) i) := by decide +kernel
  have hb : ∀ i ∈ core, Scarce source core ((hot.erase 2).erase 6) ((Finset.univ.erase 2).erase 6) i := by
    intro i hi
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_2x6_1
    · exact closed_2x6_4
    · exact closed_2x6_7
    · exact closed_2x6_8
    · exact closed_2x6_9
    · exact closed_2x6_11
  intro x w hex hgap hs
  exact solve (C := core) (D := ((hot.erase 2).erase 6)) body (by decide +kernel) (by decide +kernel)
    (fun i hi => ⟨_,hp i hi⟩) hb hex hgap hs

theorem ready_3x5 : Ready source ((Finset.univ.erase 3).erase 5) := by
  have hp : ∀ i ∈ (((Finset.univ : Finset (Fin 12)).erase 3).erase 5),
      Grant (paidRow i) source (band core ((hot.erase 3).erase 5) i) := by decide +kernel
  have hb : ∀ i ∈ core, Scarce source core ((hot.erase 3).erase 5) ((Finset.univ.erase 3).erase 5) i := by
    intro i hi
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_3x5_1
    · exact closed_3x5_4
    · exact closed_3x5_7
    · exact closed_3x5_8
    · exact closed_3x5_9
    · exact closed_3x5_11
  intro x w hex hgap hs
  exact solve (C := core) (D := ((hot.erase 3).erase 5)) body (by decide +kernel) (by decide +kernel)
    (fun i hi => ⟨_,hp i hi⟩) hb hex hgap hs


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint944Alt
