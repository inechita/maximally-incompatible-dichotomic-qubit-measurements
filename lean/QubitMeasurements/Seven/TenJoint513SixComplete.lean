import QubitMeasurements.Seven.TenJoint513SixOps00
import QubitMeasurements.Seven.TenJoint513Six

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint513Six
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem map_6_0 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 0
      (select ledger selector0) ![0,0,1,2,3,4,0,5,6,7,8,9,10,11] ![0,0,0,0,12,0,0,13,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_0 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 0 :=
  use_cone map_6_0 allPaid node0

theorem map_6_3 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 3
      (select ledger selector1) ![0,1,2,0,3,4,0,5,6,7,8,9,10,11] ![0,0,0,0,12,0,0,13,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_3 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 3 :=
  use_cone map_6_3 allPaid node1

theorem map_6_5 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 5
      (select ledger selector2) ![0,1,2,3,4,0,0,5,6,7,8,9,10,11] ![0,0,0,0,12,0,0,13,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_5 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 5 :=
  use_cone map_6_5 allPaid node2

theorem map_6_9 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 9
      (select ledger selector3) ![0,1,2,3,4,5,0,6,7,0,8,9,10,11] ![0,0,0,0,12,0,0,13,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_9 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 9 :=
  use_cone map_6_9 allPaid node3

theorem map_6_10 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 10
      (select ledger selector4) ![0,1,2,3,4,5,0,6,7,8,0,9,10,11] ![0,0,0,0,12,0,0,13,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_10 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 10 :=
  use_cone map_6_10 allPaid node4

theorem map_6_12 :
    MapOK source core (hot.erase 6) (Finset.univ.erase 6) 12
      (select ledger selector5) ![0,1,2,3,4,5,0,6,7,8,9,10,0,11] ![0,0,0,0,12,0,0,13,0,0,0,14,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem closed_6_12 :
    Scarce source core (hot.erase 6) (Finset.univ.erase 6) 12 :=
  use_cone map_6_12 allPaid node5

theorem map_11_0 :
    MapOK source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 0
      (select ledger selector6) ![0,0,1,2,3,4,5,0,6,7,8,0,9,10] ![0,0,0,0,11,0,12,0,0,0,0,0,0,13] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_0 :
    Scarce source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 0 :=
  use_cone map_11_0 allPaid node6

theorem map_11_3 :
    MapOK source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 3
      (select ledger selector7) ![0,1,2,0,3,4,5,0,6,7,8,0,9,10] ![0,0,0,0,11,0,12,0,0,0,0,0,0,13] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_3 :
    Scarce source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 3 :=
  use_cone map_11_3 allPaid node7

theorem map_11_5 :
    MapOK source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 5
      (select ledger selector8) ![0,1,2,3,4,0,5,0,6,7,8,0,9,10] ![0,0,0,0,11,0,12,0,0,0,0,0,0,13] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_5 :
    Scarce source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 5 :=
  use_cone map_11_5 allPaid node8

theorem map_11_9 :
    MapOK source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 9
      (select ledger selector9) ![0,1,2,3,4,5,6,0,7,0,8,0,9,10] ![0,0,0,0,11,0,12,0,0,0,0,0,0,13] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_9 :
    Scarce source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 9 :=
  use_cone map_11_9 allPaid node9

theorem map_11_10 :
    MapOK source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 10
      (select ledger selector10) ![0,1,2,3,4,5,6,0,7,8,0,0,9,10] ![0,0,0,0,11,0,12,0,0,0,0,0,0,13] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_10 :
    Scarce source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 10 :=
  use_cone map_11_10 allPaid node10

theorem map_11_12 :
    MapOK source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 12
      (select ledger selector11) ![0,1,2,3,4,5,6,0,7,8,9,0,0,10] ![0,0,0,0,11,0,12,0,0,0,0,0,0,13] 60 60 := by
  constructor <;> decide +kernel

theorem closed_11_12 :
    Scarce source core ((hot.erase 11).erase 7) ((Finset.univ.erase 11).erase 7) 12 :=
  use_cone map_11_12 allPaid node11

theorem remainder_6 : remainder 6 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_6_0
  · exact closed_6_3
  · exact closed_6_5
  · exact closed_6_9
  · exact closed_6_10
  · exact closed_6_12

theorem remainder_11 : tandem := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_11_0
  · exact closed_11_3
  · exact closed_11_5
  · exact closed_11_9
  · exact closed_11_10
  · exact closed_11_12

/-! The strict twelve-contact bound, including both exchanges and
all six choices of a minimum on each surviving support. -/
theorem strict513 : Nine.Canonical (· < benchmark) 687211872999 :=
  reduced remainder_6 remainder_11

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed513 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 687211872999))) :
    normSum x < benchmark :=
  Nine.signed strict513 σ d hc he

theorem ratio513 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 687211872999))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict513 σ d hx he

/-! Negative controls. Distinguish key substitution, a shifted
selector, an unpaid leaf and a corrupt ordered-sum claim. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 543481) ≠
      unpack 687211873000 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector6 node6) ![1,0,2,3,4,22,6,7,8,10,11,12,23,15] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector6) [] := by decide +kernel

theorem wrong_sum :
    ¬ A10Plain.PairEq ledger 10 1 10 := by
  unfold A10Plain.PairEq
  decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint513Six
