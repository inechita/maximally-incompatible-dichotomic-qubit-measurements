import QubitMeasurements.Seven.LossTree67Part4

/-! Signed forms of the strict comparison for key K86069218871. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V3}
variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark67 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 86069218871))) :
    normSum x < benchmark :=
  bound reads67 initial67 payable67 node67_131 key67 key_binding67 σ d hc he

theorem benchmark67_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 86069218871))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark67 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.Loss
