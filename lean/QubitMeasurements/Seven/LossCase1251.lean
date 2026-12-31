import QubitMeasurements.Seven.LossTree1251Part3

/-! Signed forms of the strict comparison for key K6917529029554929735. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V3}
variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark1251 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 6917529029554929735))) :
    normSum x < benchmark :=
  bound reads1251 initial1251 payable1251 node1251_81 key1251 key_binding1251 σ d hc he

theorem benchmark1251_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 6917529029554929735))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark1251 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.Loss
