import QubitMeasurements.Seven.LossProof65

/-! Signed forms of the strict comparison for key K82913460293. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V3}
variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark65 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 82913460293))) :
    normSum x < benchmark :=
  marked_bound signs65 body65 ready65 key65 key_binding65 σ d hc he

theorem benchmark65_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 82913460293))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark65 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.Loss
