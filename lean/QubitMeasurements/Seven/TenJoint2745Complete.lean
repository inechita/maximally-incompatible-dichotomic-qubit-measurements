import QubitMeasurements.Seven.TenJoint2745Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2745
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 2745.
All six choices of the minimum are retained. No exchange hypothesis. -/
theorem strict2745 : Nine.Canonical (· < benchmark) 577023712055525463 :=
  reduced remainder

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed2745 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 577023712055525463))) :
    normSum x < benchmark :=
  Nine.signed strict2745 σ d hc he

theorem ratio2745 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 577023712055525463))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict2745 σ d hx he

/-! Rejection controls for the key, root selector, empty cut and
incomplete multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 730707) ≠
      unpack 577023712055525464 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector20 node20) ![1,0,2,3,4,5,6,7,8,9,10,11,12,13,14] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector20) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,1,2,3,4,15,6,7,8,9,10,11,12,13,14] {7,5} 16 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2745
