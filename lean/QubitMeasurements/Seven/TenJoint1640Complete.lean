import QubitMeasurements.Seven.TenJoint1640Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1640
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 1640.
All six choices of the minimum are retained. A separate deficit witness survives the exchange. -/
theorem strict1640 : Nine.Canonical (· < benchmark) 1139111227361831 :=
  reduced remainder_2 remainder_3

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed1640 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1139111227361831))) :
    normSum x < benchmark :=
  Nine.signed strict1640 σ d hc he

theorem ratio1640 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 1139111227361831))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict1640 σ d hx he

/-! Rejection controls for the key, root selector, empty cut and
incomplete multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 608075) ≠
      unpack 1139111227361832 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector97 node97) ![1,0,2,3,4,5,6,7,8,9,10,11,12,13,14] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector97) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,1,15,3,21,20,31,7,34,9,10,11,12,13,14] {2,5} 35 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1640
