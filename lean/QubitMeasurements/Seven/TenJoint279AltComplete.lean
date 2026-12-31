import QubitMeasurements.Seven.TenJoint279AltMaps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 279.
All six choices of a minimum, including ties, are retained. -/
theorem strict279 : Nine.Canonical (· < benchmark) 85933437471 :=
  reduced ready_1 ready_10

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed279 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 85933437471))) :
    normSum x < benchmark :=
  Nine.signed strict279 σ d hc he

theorem ratio279 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 85933437471))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict279 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a binary merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 1 606965) ≠
      unpack 85933437472 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector0 node0) ![1,0,2,3,4,5,6,7,8,9,10,11,12] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector0) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,1,2,3,4,5,6,16,8,9,15,14,19] {1} 21 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
