import QubitMeasurements.Seven.TenthFrameScreen

/-! A homogeneous neighborhood of the cube ratios. Inclusive comparisons on the two prices and on the length ratio are intentional. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

/-- The strict chord comparison leaves three closed faces. -/
structure Central (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) : Prop where
  length : 25 * r 1 ≤ 9 * r 0
  chord : 15 * (w 2 - w 9) + 9 * (w 0 + w 9 + (w 1 + w 9)) < 16 * r 1
  west_price : 6 * (w 3 + w 9) ≤ 9 * w 4 + 25 * (w 1 + w 9)
  east_price : 6 * (w 5 + w 9) ≤ 9 * w 7 + 25 * (w 0 + w 9)

theorem combined (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) :
    (w 3 + w 9 + w 4) * west r w + (w 5 + w 9 + w 7) * east r w =
      (r 1 + (w 0 + w 9 + (w 1 + w 9))) * delta r w := by
  unfold west east delta left right
  ring

theorem Central.strict {r : Fin 7 → ℝ} (hc : Central r w)
    (hd : 0 < delta r w) (hw : 0 ≤ west r w) (he : 0 ≤ east r w) :
    3 * cost r w < 5 * gain r w := by
  unfold cost gain
  linarith only [combined r w,mul_lt_mul_of_pos_right hc.chord hd,
    mul_le_mul_of_nonneg_right hc.west_price hw,mul_le_mul_of_nonneg_right hc.east_price he]

theorem Expansion.outside (h : Expansion x w) {r : Fin 7 → ℝ} (hr : Root w r)
    (hs : Screen r w) : ¬ Central r w := by
  intro hc
  rw [h.root_iff.mp hr] at hs hc
  obtain ⟨hd,hw,he,hg⟩ := h.positive
  have hm : 3 * cost (squares x) w < 5 * gain (squares x) w := hc.strict hd hw.le he.le
  have hl : 5 * ‖x 1‖ ≤ 3 * ‖x 0‖ := by
    by_contra! hn
    have ht := hc.length
    nlinarith only [ht,mul_pos (sub_pos.mpr hn)
      (show 0 < 5 * ‖x 1‖ + 3 * ‖x 0‖ by
        have := h.nonzero.1
        positivity)]
  have ht : ‖x 1‖ * cost (squares x) w < ‖x 0‖ * gain (squares x) w := by
    linarith only [mul_lt_mul_of_pos_left hm h.nonzero.2,mul_le_mul_of_nonneg_right hl hg.le]
  have hs' := pow_lt_pow_left₀ ht (mul_pos h.nonzero.2 hs.1).le (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,mul_pow] at hs'
  exact (not_lt_of_ge hs.2) hs'

theorem Expansion.central_exclude (h : Expansion x w) {r : Fin 7 → ℝ} (hr : Root w r)
    (hc : Central r w) : normSum x < R 7 :=
  h.exclude_of_fail hr fun hs => h.outside hr hs hc

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
