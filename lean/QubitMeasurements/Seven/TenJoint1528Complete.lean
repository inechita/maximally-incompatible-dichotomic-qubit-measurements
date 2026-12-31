import QubitMeasurements.Seven.TenJoint1528Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 1528.
The exchanged pair can tie, and all six choices of a minimum are covered
in both branches. -/
theorem strict1528 : Nine.Canonical (· < benchmark) 565148977811015 :=
  reduced remainder_1 remainder_4

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed1528 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 565148977811015))) :
    normSum x < benchmark :=
  Nine.signed strict1528 σ d hc he

theorem ratio1528 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 565148977811015))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict1528 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 1 608083) ≠
      unpack 565148977811016 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector114 node114) ![72,33,0,3,4,5,6,7,8,73,9,11] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector114) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,12,2,3,4,5,6,7,8,9,17,18] {6,5} 15 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
