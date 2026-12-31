import QubitMeasurements.Seven.TenJoint534Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint534
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 534.
The exchanged pair can tie, and all six choices of a minimum are covered
in both branches. -/
theorem strict534 : Nine.Canonical (· < benchmark) 893370630555 :=
  reduced remainder_0 remainder_13

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed534 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 893370630555))) :
    normSum x < benchmark :=
  Nine.signed strict534 σ d hc he

theorem ratio534 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 893370630555))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict534 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 576227) ≠
      unpack 893370630556 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector101 node101) ![19,28,0,1,3,4,5,6,7,8,9,10,29,12,13] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector101) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![15,1,2,3,4,5,6,7,8,9,10,11,12,13,14] {3,0} 17 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint534
