import QubitMeasurements.Seven.TenJoint1544AltOps02
import QubitMeasurements.Seven.TenJoint1544Alt

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def move_2x0 : Fin 16 → Fin 14 := ![0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13]

theorem direct_2x0 : Ready source ((Finset.univ.erase 2).erase 0) := by
  have hd : ∀ j a, (select ledger selector0).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ (((Finset.univ : Finset (Fin 16)).erase 2).erase 0), ∀ a b,
      component (select ledger selector0) a b (move_2x0 j) =
        ((60 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node0 allPaid (w := deposit move_2x0 w 60)
  refine carry h (deposit_nonneg h.pos move_2x0 60) hd ?_
  intro a b
  exact deposit_sum hs move_2x0 (by decide : 0 < (60 : ℕ)) (component source a b)
    (component (select ledger selector0) a b) (fun j hj => hm j hj a b)

def move_2x12x3 : Fin 16 → Fin 13 := ![0,1,0,0,2,3,4,5,6,7,8,9,0,10,11,12]

theorem direct_2x12x3 : Ready source (((Finset.univ.erase 2).erase 12).erase 3) := by
  have hd : ∀ j a, (select ledger selector1).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ ((((Finset.univ : Finset (Fin 16)).erase 2).erase 12).erase 3), ∀ a b,
      component (select ledger selector1) a b (move_2x12x3 j) =
        ((240 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node1 allPaid (w := deposit move_2x12x3 w 240)
  refine carry h (deposit_nonneg h.pos move_2x12x3 240) hd ?_
  intro a b
  exact deposit_sum hs move_2x12x3 (by decide : 0 < (240 : ℕ)) (component source a b)
    (component (select ledger selector1) a b) (fun j hj => hm j hj a b)

def move_2x12x7 : Fin 16 → Fin 13 := ![0,1,0,2,3,4,5,0,6,7,8,9,0,10,11,12]

theorem direct_2x12x7 : Ready source (((Finset.univ.erase 2).erase 12).erase 7) := by
  have hd : ∀ j a, (select ledger selector2).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ ((((Finset.univ : Finset (Fin 16)).erase 2).erase 12).erase 7), ∀ a b,
      component (select ledger selector2) a b (move_2x12x7 j) =
        ((120 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node2 allPaid (w := deposit move_2x12x7 w 120)
  refine carry h (deposit_nonneg h.pos move_2x12x7 120) hd ?_
  intro a b
  exact deposit_sum hs move_2x12x7 (by decide : 0 < (120 : ℕ)) (component source a b)
    (component (select ledger selector2) a b) (fun j hj => hm j hj a b)

def move_12x0x3 : Fin 16 → Fin 13 := ![0,0,1,0,2,3,4,5,6,7,8,9,0,10,11,12]

theorem direct_12x0x3 : Ready source (((Finset.univ.erase 12).erase 0).erase 3) := by
  have hd : ∀ j a, (select ledger selector3).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ ((((Finset.univ : Finset (Fin 16)).erase 12).erase 0).erase 3), ∀ a b,
      component (select ledger selector3) a b (move_12x0x3 j) =
        ((60 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node3 allPaid (w := deposit move_12x0x3 w 60)
  refine carry h (deposit_nonneg h.pos move_12x0x3 60) hd ?_
  intro a b
  exact deposit_sum hs move_12x0x3 (by decide : 0 < (60 : ℕ)) (component source a b)
    (component (select ledger selector3) a b) (fun j hj => hm j hj a b)

def move_12x0x7 : Fin 16 → Fin 13 := ![0,0,1,2,3,4,5,0,6,7,8,9,0,10,11,12]

theorem direct_12x0x7 : Ready source (((Finset.univ.erase 12).erase 0).erase 7) := by
  have hd : ∀ j a, (select ledger selector4).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ ((((Finset.univ : Finset (Fin 16)).erase 12).erase 0).erase 7), ∀ a b,
      component (select ledger selector4) a b (move_12x0x7 j) =
        ((180 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node4 allPaid (w := deposit move_12x0x7 w 180)
  refine carry h (deposit_nonneg h.pos move_12x0x7 180) hd ?_
  intro a b
  exact deposit_sum hs move_12x0x7 (by decide : 0 < (180 : ℕ)) (component source a b)
    (component (select ledger selector4) a b) (fun j hj => hm j hj a b)

def move_12x5x3 : Fin 16 → Fin 13 := ![0,1,2,0,3,0,4,5,6,7,8,9,0,10,11,12]

theorem direct_12x5x3 : Ready source (((Finset.univ.erase 12).erase 5).erase 3) := by
  have hd : ∀ j a, (select ledger selector361).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ ((((Finset.univ : Finset (Fin 16)).erase 12).erase 5).erase 3), ∀ a b,
      component (select ledger selector361) a b (move_12x5x3 j) =
        ((420 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node361 allPaid (w := deposit move_12x5x3 w 420)
  refine carry h (deposit_nonneg h.pos move_12x5x3 420) hd ?_
  intro a b
  exact deposit_sum hs move_12x5x3 (by decide : 0 < (420 : ℕ)) (component source a b)
    (component (select ledger selector361) a b) (fun j hj => hm j hj a b)

def move_12x5x7 : Fin 16 → Fin 13 := ![0,1,2,3,4,0,5,0,6,7,8,9,0,10,11,12]

theorem direct_12x5x7 : Ready source (((Finset.univ.erase 12).erase 5).erase 7) := by
  have hd : ∀ j a, (select ledger selector471).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ ((((Finset.univ : Finset (Fin 16)).erase 12).erase 5).erase 7), ∀ a b,
      component (select ledger selector471) a b (move_12x5x7 j) =
        ((960 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node471 allPaid (w := deposit move_12x5x7 w 960)
  refine carry h (deposit_nonneg h.pos move_12x5x7 960) hd ?_
  intro a b
  exact deposit_sum hs move_12x5x7 (by decide : 0 < (960 : ℕ)) (component source a b)
    (component (select ledger selector471) a b) (fun j hj => hm j hj a b)

def move_12x10x3 : Fin 16 → Fin 13 := ![0,1,2,0,3,4,5,6,7,8,0,9,0,10,11,12]

theorem direct_12x10x3 : Ready source (((Finset.univ.erase 12).erase 10).erase 3) := by
  have hd : ∀ j a, (select ledger selector472).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ ((((Finset.univ : Finset (Fin 16)).erase 12).erase 10).erase 3), ∀ a b,
      component (select ledger selector472) a b (move_12x10x3 j) =
        ((360 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node472 allPaid (w := deposit move_12x10x3 w 360)
  refine carry h (deposit_nonneg h.pos move_12x10x3 360) hd ?_
  intro a b
  exact deposit_sum hs move_12x10x3 (by decide : 0 < (360 : ℕ)) (component source a b)
    (component (select ledger selector472) a b) (fun j hj => hm j hj a b)

def move_12x10x7 : Fin 16 → Fin 13 := ![0,1,2,3,4,5,6,0,7,8,0,9,0,10,11,12]

theorem direct_12x10x7 : Ready source (((Finset.univ.erase 12).erase 10).erase 7) := by
  have hd : ∀ j a, (select ledger selector473).form j a a = 0 := by decide +kernel
  have hm : ∀ j ∈ ((((Finset.univ : Finset (Fin 16)).erase 12).erase 10).erase 7), ∀ a b,
      component (select ledger selector473) a b (move_12x10x7 j) =
        ((60 : ℕ) : ℤ) * component source a b j := by decide +kernel
  intro x w h _ hs
  apply node473 allPaid (w := deposit move_12x10x7 w 60)
  refine carry h (deposit_nonneg h.pos move_12x10x7 60) hd ?_
  intro a b
  exact deposit_sum hs move_12x10x7 (by decide : 0 < (60 : ℕ)) (component source a b)
    (component (select ledger selector473) a b) (fun j hj => hm j hj a b)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
