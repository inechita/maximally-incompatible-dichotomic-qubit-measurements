import QubitMeasurements.Seven.TenJoint152Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 152.
The exchanged pair can tie, and all 6 choices of a minimum are covered
in both branches. -/
theorem strict152 : Nine.Canonical (· < benchmark) 27111994663 :=
  reduced remainder_0 remainder_11

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed152 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 27111994663))) :
    normSum x < benchmark :=
  Nine.signed strict152 σ d hc he

theorem ratio152 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 27111994663))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict152 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 543463) ≠
      unpack 27111994664 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector466 node466) ![0,161,1,2,3,4,5,6,7,8,10,162,11,12] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector466) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,1,2,3,4,14,6,7,15,9,10,11,24,26] {1,5} 28 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
