import QubitMeasurements.Seven.TenJoint176Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint176
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 176.
All six choices of a minimum, including ties, are retained. -/
theorem strict176 : Nine.Canonical (· < benchmark) 27682410823 :=
  reduced branches

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed176 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 27682410823))) :
    normSum x < benchmark :=
  Nine.signed strict176 σ d hc he

theorem ratio176 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 27682410823))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict176 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 1 853327) ≠
      unpack 27682410824 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector31 node31) ![1,0,2,3,30,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector31) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,1,2,23,4,5,6,7,8,9,20,11,12,13,14,15,16,17,18,19] {11,2} 25 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint176
