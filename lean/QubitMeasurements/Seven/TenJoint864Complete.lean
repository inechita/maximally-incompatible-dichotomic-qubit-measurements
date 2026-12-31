import QubitMeasurements.Seven.TenJoint864Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint864
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 864.
All six choices of a minimum, including ties, are retained. -/
theorem strict864 : Nine.Canonical (· < benchmark) 8811129636955 :=
  reduced branches

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed864 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 8811129636955))) :
    normSum x < benchmark :=
  Nine.signed strict864 σ d hc he

theorem ratio864 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 8811129636955))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict864 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 618051) ≠
      unpack 8811129636956 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector86 node86) ![0,20,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector86) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,1,17,3,4,5,6,7,8,9,10,11,12,13,14,15,16] {2,8} 18 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint864
