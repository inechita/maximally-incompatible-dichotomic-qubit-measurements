import QubitMeasurements.Seven.LossProof283

/-! Signed forms of the strict comparison for key K5497565750069. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V3}
variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark283 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5497565750069))) :
    normSum x < benchmark :=
  marked_bound signs283 body283 ready283 key283 key_binding283 σ d hc he

theorem benchmark283_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 5497565750069))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark283 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.Loss
