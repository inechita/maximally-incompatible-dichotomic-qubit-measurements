import QubitMeasurements.Seven.TenJoint279AltOps00
import QubitMeasurements.Seven.TenJoint279Alt

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_1_0 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 0
      (select ledger selector0) ![0,0,0,1,2,3,4,5,6,7,8] ![0,0,9,10,0,0,0,0,11,0,12] 960 60 := by
  constructor <;> decide +kernel

theorem closed_1_0 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 0 :=
  use_cone map_1_0 allPaid node0

theorem map_1_4 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 4
      (select ledger selector1) ![0,0,1,2,0,3,4,5,6,7,8] ![0,0,9,10,0,0,0,0,11,0,12] 1080 60 := by
  constructor <;> decide +kernel

theorem closed_1_4 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 4 :=
  use_cone map_1_4 allPaid node1

theorem map_1_5 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 5
      (select ledger selector4) ![0,0,1,2,3,0,4,5,6,7,8] ![0,0,9,10,0,0,0,0,11,0,12] 960 60 := by
  constructor <;> decide +kernel

theorem closed_1_5 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 5 :=
  use_cone map_1_5 allPaid node4

theorem map_1_6 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 6
      (select ledger selector5) ![0,0,1,2,3,4,0,5,6,7,8] ![0,0,9,10,0,0,0,0,11,0,12] 1080 60 := by
  constructor <;> decide +kernel

theorem closed_1_6 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 6 :=
  use_cone map_1_6 allPaid node5

theorem map_1_7 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 7
      (select ledger selector6) ![0,0,1,2,3,4,5,0,6,7,8] ![0,0,9,10,0,0,0,0,11,0,12] 180 60 := by
  constructor <;> decide +kernel

theorem closed_1_7 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 7 :=
  use_cone map_1_7 allPaid node6

theorem map_1_9 :
    MapOK source core (hot.erase 1) (Finset.univ.erase 1) 9
      (select ledger selector7) ![0,0,1,2,3,4,5,6,7,0,8] ![0,0,9,10,0,0,0,0,11,0,12] 720 60 := by
  constructor <;> decide +kernel

theorem closed_1_9 :
    Scarce source core (hot.erase 1) (Finset.univ.erase 1) 9 :=
  use_cone map_1_9 allPaid node7

theorem map_10_0 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 0
      (select ledger selector10) ![0,0,1,2,3,4,5,6,7,8,0] ![0,9,10,11,0,0,0,0,12,0,0] 1080 60 := by
  constructor <;> decide +kernel

theorem closed_10_0 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 0 :=
  use_cone map_10_0 allPaid node10

theorem map_10_4 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 4
      (select ledger selector11) ![0,1,2,3,0,4,5,6,7,8,0] ![0,9,10,11,0,0,0,0,12,0,0] 1080 60 := by
  constructor <;> decide +kernel

theorem closed_10_4 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 4 :=
  use_cone map_10_4 allPaid node11

theorem map_10_5 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 5
      (select ledger selector13) ![0,1,2,3,4,0,5,6,7,8,0] ![0,9,10,11,0,0,0,0,12,0,0] 720 60 := by
  constructor <;> decide +kernel

theorem closed_10_5 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 5 :=
  use_cone map_10_5 allPaid node13

theorem map_10_6 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 6
      (select ledger selector14) ![0,1,2,3,4,5,0,6,7,8,0] ![0,9,10,11,0,0,0,0,12,0,0] 840 60 := by
  constructor <;> decide +kernel

theorem closed_10_6 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 6 :=
  use_cone map_10_6 allPaid node14

theorem map_10_7 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 7
      (select ledger selector15) ![0,1,2,3,4,5,6,0,7,8,0] ![0,9,10,11,0,0,0,0,12,0,0] 240 60 := by
  constructor <;> decide +kernel

theorem closed_10_7 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 7 :=
  use_cone map_10_7 allPaid node15

theorem map_10_9 :
    MapOK source core (hot.erase 10) (Finset.univ.erase 10) 9
      (select ledger selector16) ![0,1,2,3,4,5,6,7,8,0,0] ![0,9,10,11,0,0,0,0,12,0,0] 840 60 := by
  constructor <;> decide +kernel

theorem closed_10_9 :
    Scarce source core (hot.erase 10) (Finset.univ.erase 10) 9 :=
  use_cone map_10_9 allPaid node16

theorem ready_1 : Ready source (Finset.univ.erase 1) := by
  have hp : ∀ i ∈ ((Finset.univ : Finset (Fin 11)).erase 1),
      Grant (paidRow i) source (band core (hot.erase 1) i) := by decide +kernel
  have hb : ∀ i ∈ core, Scarce source core (hot.erase 1) (Finset.univ.erase 1) i := by
    intro i hi
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_1_0
    · exact closed_1_4
    · exact closed_1_5
    · exact closed_1_6
    · exact closed_1_7
    · exact closed_1_9
  intro x w hex hgap hs
  exact solve (C := core) (D := (hot.erase 1)) body (by decide +kernel) (by decide +kernel)
    (fun i hi => ⟨_,hp i hi⟩) hb hex hgap hs

theorem ready_10 : Ready source (Finset.univ.erase 10) := by
  have hp : ∀ i ∈ ((Finset.univ : Finset (Fin 11)).erase 10),
      Grant (paidRow i) source (band core (hot.erase 10) i) := by decide +kernel
  have hb : ∀ i ∈ core, Scarce source core (hot.erase 10) (Finset.univ.erase 10) i := by
    intro i hi
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_10_0
    · exact closed_10_4
    · exact closed_10_5
    · exact closed_10_6
    · exact closed_10_7
    · exact closed_10_9
  intro x w hex hgap hs
  exact solve (C := core) (D := (hot.erase 10)) body (by decide +kernel) (by decide +kernel)
    (fun i hi => ⟨_,hp i hi⟩) hb hex hgap hs


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
