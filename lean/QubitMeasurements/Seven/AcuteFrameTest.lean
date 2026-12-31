import QubitMeasurements.Seven.AcuteFrameBound

/-! A22 (13,81) for all signed copies and every compatible Gram diagonal in the normalized and homogeneous formulations. -/

namespace QubitSettings.Seven.Census.Thirteen.AcuteFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark0081 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 120712859669))) :
    normSum x < benchmark := by
  obtain ⟨w,h⟩ := expand0081 σ d hc he
  rw [← (identify0081 σ d hc he).1]
  exact h.strict_score

theorem benchmark0081_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 120712859669))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark0081 σ d hc ht)

theorem exclude0081 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 120712859669))) :
    normSum x < R 7 := (benchmark0081 σ d hc he).trans_le benchmark_le_R

theorem exclude0081_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 120712859669))) :
    normSum x / maxSignedSum x < R 7 :=
  (benchmark0081_ratio σ d hx he).trans_le benchmark_le_R

end

end QubitSettings.Seven.Census.Thirteen.AcuteFrame
