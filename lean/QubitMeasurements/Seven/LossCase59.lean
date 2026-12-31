import QubitMeasurements.Seven.LossProof59B

/-! Signed forms of the strict comparison for key K77544310611. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem ready59 : Ready source59 Finset.univ := by
  refine exchange (C := {1,9}) (D := {2,8}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ready59A
  · exact ready59B

local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V3}
variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark59 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611))) :
    normSum x < benchmark :=
  marked_bound signs59 body59 ready59 key59 key_binding59 σ d hc he

theorem benchmark59_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark59 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.Loss
