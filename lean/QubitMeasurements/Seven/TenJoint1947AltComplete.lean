import QubitMeasurements.Seven.TenJoint1947AltMaps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 1947.
All six choices of a minimum, including ties, are retained. -/
theorem strict1947 : Nine.Canonical (· < benchmark) 9572348234565459 :=
  reduced direct4 branches

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed1947 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 9572348234565459))) :
    normSum x < benchmark :=
  Nine.signed strict1947 σ d hc he

theorem ratio1947 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 9572348234565459))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict1947 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 726611) ≠
      unpack 9572348234565460 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector20 node20) ![15,14,16,17,18,19,20,21,22,9,10,11,12] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector20) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![14,15,16,23,45,27,20,21,22,31,24,28,29] {3,0} 25 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
