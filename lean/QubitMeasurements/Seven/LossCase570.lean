import QubitMeasurements.Seven.LossTree570Part7

/-! Signed forms of the strict comparison for key K1688849860751955. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V3}
variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark570 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1688849860751955))) :
    normSum x < benchmark :=
  bound reads570 initial570 payable570 node570_235 key570 key_binding570 σ d hc he

theorem benchmark570_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 1688849860751955))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark570 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.Loss
