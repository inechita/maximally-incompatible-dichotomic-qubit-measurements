import QubitMeasurements.Seven.SharedPairBound

/-! A5 (13,289) for all signed copies and every compatible Gram diagonal in the normalized and homogeneous formulations. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark0289 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5566281419539))) :
    normSum x < benchmark := by
  obtain ⟨w,h⟩ := expand0289 σ d hc he
  rw [← (identify0289 σ d hc he).1]
  exact h.strict_score

theorem benchmark0289_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 5566281419539))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark0289 σ d hc ht)

theorem exclude0289 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5566281419539))) :
    normSum x < R 7 := (benchmark0289 σ d hc he).trans_le benchmark_le_R

theorem exclude0289_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 5566281419539))) :
    normSum x / maxSignedSum x < R 7 :=
  (benchmark0289_ratio σ d hx he).trans_le benchmark_le_R

end

end QubitSettings.Seven.Census.Thirteen.SharedPair
