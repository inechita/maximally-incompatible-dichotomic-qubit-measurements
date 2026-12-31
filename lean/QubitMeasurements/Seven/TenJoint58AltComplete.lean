import QubitMeasurements.Seven.TenJoint58AltMaps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 58.
All six choices of a minimum, including ties, are retained. -/
theorem strict58 : Nine.Canonical (· < benchmark) 12889399527 :=
  reduced direct ready_1x9 ready_5

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed58 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 12889399527))) :
    normSum x < benchmark :=
  Nine.signed strict58 σ d hc he

theorem ratio58 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 12889399527))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict58 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a binary merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 1 607847) ≠
      unpack 12889399528 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector0 node0) ![1,0,2,3,4,5,6,7,8,9,10,11,12,13] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector0) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![14,1,15,3,16,5,6,7,8,9,10,11,12,13] {8} 17 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
