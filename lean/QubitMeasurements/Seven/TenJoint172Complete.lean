import QubitMeasurements.Seven.TenJoint172Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint172
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 172.
All six choices of a minimum, including ties, are retained. -/
theorem strict172 : Nine.Canonical (· < benchmark) 27648864551 :=
  reduced branches

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed172 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 27648864551))) :
    normSum x < benchmark :=
  Nine.signed strict172 σ d hc he

theorem ratio172 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 27648864551))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict172 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 547555) ≠
      unpack 27648864552 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector69 node69) ![34,0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector69) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![23,30,2,3,4,5,6,7,8,9,10,11,24,13,14,15,16,17,18,19,20,21] {4,0} 26 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint172
