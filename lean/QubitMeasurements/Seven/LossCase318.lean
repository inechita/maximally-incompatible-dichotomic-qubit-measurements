import QubitMeasurements.Seven.LossProof318

/-! Signed forms of the strict comparison for key K18279398445115. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V3}
variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark318 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 18279398445115))) :
    normSum x < benchmark :=
  marked_bound signs318 body318 ready318 key318 key_binding318 σ d hc he

theorem benchmark318_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 18279398445115))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark318 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.Loss
