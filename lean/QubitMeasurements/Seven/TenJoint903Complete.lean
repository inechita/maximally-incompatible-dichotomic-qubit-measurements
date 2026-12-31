import QubitMeasurements.Seven.TenJoint903Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 903.
The exchanged pair can tie, and all six choices of a minimum are covered
in both branches. -/
theorem strict903 : Nine.Canonical (· < benchmark) 13194140920359 :=
  reduced remainder_2 remainder_10

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed903 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 13194140920359))) :
    normSum x < benchmark :=
  Nine.signed strict903 σ d hc he

theorem ratio903 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 13194140920359))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict903 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 724563) ≠
      unpack 13194140920360 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector1112 node1112) ![51,0,96,1,3,4,5,6,7,9,10,11,97,12,13,14] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector1112) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,16,2,17,4,5,6,7,8,9,10,11,12,13,14,15] {5,2} 18 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
