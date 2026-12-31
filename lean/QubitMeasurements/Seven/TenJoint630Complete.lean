import QubitMeasurements.Seven.TenJoint630Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint630
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 630.
Each exchanged pair can tie, and all six choices of a minimum are covered
in all four branches. -/
theorem strict630 : Nine.Canonical (· < benchmark) 1241321571375 :=
  reduced remainder_1x4 remainder_1x5 remainder_9x4 remainder_9x5

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed630 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1241321571375))) :
    normSum x < benchmark :=
  Nine.signed strict630 σ d hc he

theorem ratio630 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 1241321571375))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict630 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 682595) ≠
      unpack 1241321571376 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector40 node40) ![43,16,0,2,3,4,5,7,8,44,9,10,12] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector40) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![16,0,2,13,4,5,6,18,8,9,23,19,21] {1,3} 24 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint630
