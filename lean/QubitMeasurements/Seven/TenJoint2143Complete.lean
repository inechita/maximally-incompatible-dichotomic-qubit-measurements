import QubitMeasurements.Seven.TenJoint2143Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2143
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 2143.
The exchanged pair can tie, and all 6 choices of a minimum are covered
in both branches. -/
theorem strict2143 : Nine.Canonical (· < benchmark) 36029639369425831 :=
  reduced remainder_1 remainder_2

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed2143 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 36029639369425831))) :
    normSum x < benchmark :=
  Nine.signed strict2143 σ d hc he

theorem ratio2143 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 36029639369425831))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict2143 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 607835) ≠
      unpack 36029639369425832 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector85 node85) ![1,34,2,3,4,5,6,7,8,9,35,11,12,13] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector85) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![14,0,15,3,4,5,6,19,8,9,10,11,12,13] {2,5} 21 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2143
