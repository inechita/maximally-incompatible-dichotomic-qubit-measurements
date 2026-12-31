import QubitMeasurements.Seven.OppositeSaturation

/-! Signed optimizer exclusion at (13,411), K175933671902727. Every change of signs and ordering is allowed. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

theorem strict411 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 175933671902727))) :
    normSum x < benchmark ∧ normSum x < R 7 := by
  obtain ⟨hn,hi⟩ := identify411 σ d hc he
  have ht := hn.symm.trans_lt (input_score hi)
  exact ⟨ht,ht.trans_le benchmark_le_R⟩

theorem strict_ratio411 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 175933671902727))) :
    normSum x / maxSignedSum x < benchmark ∧ normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := normal_form hx he
  rw [← hl]
  exact strict411 σ d hc ht

theorem exclude411 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (hs : normSum x / maxSignedSum x = R 7) :
    ¬ AtMax x (Transport.mask σ d (unpack 175933671902727)) :=
  fun he => (strict_ratio411 σ d hx he).2.ne hs

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
