import QubitMeasurements.Seven.TenJoint3602Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 3602.
All six choices of a minimum, including ties, are retained. -/
theorem strict3602 : Nine.Canonical (· < benchmark) 5188159991713890391 :=
  reduced branches

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed3602 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5188159991713890391))) :
    normSum x < benchmark :=
  Nine.signed strict3602 σ d hc he

theorem ratio3602 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 5188159991713890391))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict3602 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 1 608871) ≠
      unpack 5188159991713890392 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector304 node304) ![30,0,2,3,4,5,6,7,8,9,10,11,12,13,14] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector304) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![15,1,2,3,4,16,6,7,8,9,10,11,12,13,14] {3,10} 19 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
