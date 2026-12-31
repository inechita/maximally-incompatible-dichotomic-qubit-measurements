import QubitMeasurements.Seven.ThirdPoleConflict

/-! Strict optimizer exclusion for the eleven-ray address (13,108), K214816396311. Feasibility alone is not excluded. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


variable {w : Fin 11 → ℝ}

/-- Of the previous residual conditions, only the order of the first pair is needed. -/
theorem Expansion.strict_of_short (h : Expansion x w) (hs : ‖x 1‖ ≤ ‖x 0‖) :
    normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.toInput.cap,rfl⟩) fun ho => ?_
  exact (h.reverse25 hs).not_ge (h.order25 ho)

theorem Expansion.residual_strict (h : Expansion x w) (hr : Residual x w) :
    normSum x < R 7 :=
  h.strict_of_short hr.short.le

theorem Expansion.exclude (h : Expansion x w) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.toInput.cap,rfl⟩) fun ho => ?_
  exact (h.reverse25 (h.shorter ho).le).not_ge (h.order25 ho)

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem exclude108 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 214816396311))) :
    normSum x < R 7 := by
  obtain ⟨w,h⟩ := expand108 σ d hc he
  exact (identify108 σ d hc he).1.symm.trans_lt h.exclude

theorem exclude108_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 214816396311))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (exclude108 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
