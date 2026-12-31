import QubitMeasurements.Seven.TenJoint3826Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3826
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 3826.
The exchanged pair can tie, and all six choices of a minimum are covered
in both branches. -/
theorem strict3826 : Nine.Canonical (· < benchmark) 7421932185923486983 :=
  reduced remainder_5 remainder_6

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed3826 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 7421932185923486983))) :
    normSum x < benchmark :=
  Nine.signed strict3826 σ d hc he

theorem ratio3826 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 7421932185923486983))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict3826 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 608089) ≠
      unpack 7421932185923486984 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector58 node58) ![0,18,2,3,23,5,6,7,8,9,10,11,24,13,14,15] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector58) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![18,0,2,16,4,5,6,7,8,9,10,11,12,13,14,15] {3,7} 19 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3826
