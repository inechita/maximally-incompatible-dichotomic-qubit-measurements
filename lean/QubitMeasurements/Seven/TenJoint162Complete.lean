import QubitMeasurements.Seven.TenJoint162Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint162
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 162.
All six choices of the minimum are retained. No exchange hypothesis. -/
theorem strict162 : Nine.Canonical (· < benchmark) 27382534199 :=
  reduced remainder

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed162 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 27382534199))) :
    normSum x < benchmark :=
  Nine.signed strict162 σ d hc he

theorem ratio162 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 27382534199))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict162 σ d hx he

/-! Rejection controls for the key, root selector, empty cut and
incomplete multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 674531) ≠
      unpack 27382534200 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector61 node61) ![1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector61) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,1,29,3,4,5,6,7,19,26,10,11,12,13,14,15,16,17,18] {1,5} 33 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint162
