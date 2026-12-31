import QubitMeasurements.Seven.TenJoint1400Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1400
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 1400.
The exchanged pair can tie, and all six choices of a minimum are covered
in both branches. -/
theorem strict1400 : Nine.Canonical (· < benchmark) 283674000335079 :=
  reduced remainder_1 remainder_4

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed1400 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 283674000335079))) :
    normSum x < benchmark :=
  Nine.signed strict1400 σ d hc he

theorem ratio1400 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 283674000335079))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict1400 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 1 608027) ≠
      unpack 283674000335080 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector430 node430) ![48,33,0,3,4,5,6,7,8,9,49,10,12,13] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector430) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![20,24,2,3,4,5,15,7,8,9,10,22,12,13] {5,3} 28 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1400
