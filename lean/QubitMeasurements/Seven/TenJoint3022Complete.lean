import QubitMeasurements.Seven.TenJoint3022Maps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3022
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 3022.
All six choices of the minimum are retained. No exchange hypothesis. -/
theorem strict3022 : Nine.Canonical (· < benchmark) 1202461169235788091 :=
  reduced remainder

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed3022 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1202461169235788091))) :
    normSum x < benchmark :=
  Nine.signed strict3022 σ d hc he

theorem ratio3022 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 1202461169235788091))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict3022 σ d hx he

/-! Rejection controls for the key, root selector, empty cut and
incomplete multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 609987) ≠
      unpack 1202461169235788092 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector16 node16) ![1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector16) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![21,1,2,3,4,5,6,7,8,9,10,11,22,13,14,15,16,17] {11,7} 25 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3022
