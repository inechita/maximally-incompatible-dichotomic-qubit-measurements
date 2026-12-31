import QubitMeasurements.Seven.TenJoint720Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 720.
All six choices of a minimum, including ties, are retained. -/
theorem strict720 : Nine.Canonical (· < benchmark) 2336469878531 :=
  reduced branches

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed720 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 2336469878531))) :
    normSum x < benchmark :=
  Nine.signed strict720 σ d hc he

theorem ratio720 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 2336469878531))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict720 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 2819667) ≠
      unpack 2336469878532 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector58 node58) ![1,0,2,42,4,5,6,7,8,9,10,11,12,13,14] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector58) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,1,2,3,19,5,6,7,8,9,10,11,12,13,14] {0,9} 20 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
