import QubitMeasurements.Seven.TenJoint153Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 153.
All six choices of the minimum are retained. No exchange hypothesis. -/
theorem strict153 : Nine.Canonical (· < benchmark) 27113300023 :=
  reduced remainder

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed153 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 27113300023))) :
    normSum x < benchmark :=
  Nine.signed strict153 σ d hc he

theorem ratio153 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 27113300023))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict153 σ d hx he

/-! Rejection controls for the key, root selector, empty cut and
incomplete multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 1 608997) ≠
      unpack 27113300024 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector79 node79) ![1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector79) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,18,2,3,4,5,6,7,8,21,10,11,12,13,14,15] {3,1} 19 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153
