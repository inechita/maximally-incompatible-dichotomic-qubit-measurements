import QubitMeasurements.Seven.TenJoint1544AltMaps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

/-! The strict comparison for twelve-contact ID 1544.
All nine ordinary supports from the exchanges are retained, including ties. -/
theorem strict1544 : Nine.Canonical (· < benchmark) 598134325997621 :=
  reduced direct_2x0
    (split37 (by decide +kernel) direct_2x12x3 direct_2x12x7)
    (split37 (by decide +kernel) direct_12x0x3 direct_12x0x7)
    (split37 (by decide +kernel) direct_12x5x3 direct_12x5x7)
    (split37 (by decide +kernel) direct_12x10x3 direct_12x10x7)

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed1544 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 598134325997621))) :
    normSum x < benchmark :=
  Nine.signed strict1544 σ d hc he

theorem ratio1544 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 598134325997621))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict1544 σ d hx he

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 0 190579) ≠
      unpack 598134325997622 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector0 node0) ![1,0,2,3,4,5,6,7,8,9,10,11,12,13] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector0) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![77,78,79,95,96,82,83,84,85,93,87,88,98] {6,2} 101 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
