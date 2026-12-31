import QubitMeasurements.Seven.TenJoint1688Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1688
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 1688.
The exchanged pair can tie, and all six choices of a minimum are covered
in both branches. -/
theorem strict1688 : Nine.Canonical (· < benchmark) 1688875630081319 :=
  reduced remainder_0 remainder_12

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed1688 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1688875630081319))) :
    normSum x < benchmark :=
  Nine.signed strict1688 σ d hc he

theorem ratio1688 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 1688875630081319))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict1688 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 543467) ≠
      unpack 1688875630081320 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector39 node39) ![22,29,0,1,3,4,5,6,7,8,9,11,30,12,13,14,16] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector39) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![17,1,2,3,4,5,6,7,8,9,10,21,12,13,14,15,16] {5,0} 19 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1688
