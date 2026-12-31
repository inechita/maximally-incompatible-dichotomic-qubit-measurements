import QubitMeasurements.Seven.CrossPairOrder

/-! The two weak length orders contradict the same positive cross term. This excludes equality at (13,157) K489743847699. -/

namespace QubitSettings.Seven.Census.Thirteen.CrossPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 12 → ℝ}

/-- Neither division by a side nor strictness of the length order is needed. -/
theorem transfer_order {a b u X Y J : ℝ} (ha : 0 ≤ a) (hb : a ≤ b)
    (hu : 0 < u) (hy : 0 ≤ Y)
    (he : (a^2+u)*Y = (b^2+u)*(X+J)) : X+J ≤ Y := by
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos (sq_nonneg b) hu)
  rw [← he]
  exact mul_le_mul_of_nonneg_right (add_le_add (pow_le_pow_left₀ ha hb 2) le_rfl) hy

theorem Expansion.west_bound (h : Expansion x w) (hc : ‖x 2‖ ≤ ‖x 5‖) :
    left w + gap w ≤ right w :=
  transfer_order (norm_nonneg _) hc h.strict_weights.2.1 h.sides.2 h.west_eq

theorem Expansion.east_bound (h : Expansion x w) (he : ‖x 4‖ ≤ ‖x 3‖) :
    right w + gap w ≤ left w :=
  transfer_order (norm_nonneg _) he h.strict_weights.2.2 h.sides.1 h.east_eq

theorem Expansion.incompatible (h : Expansion x w) :
    ¬ (‖x 2‖ ≤ ‖x 5‖ ∧ ‖x 4‖ ≤ ‖x 3‖) := by
  rintro ⟨hc,he⟩
  linarith only [h.west_bound hc,h.east_bound he,h.strict_weights.1]

theorem Expansion.exclude (h : Expansion x w) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.toInput.cap,rfl⟩) fun ho => ?_
  exact h.incompatible (h.orders ho)

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem exclude157 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 489743847699))) :
    normSum x < R 7 := by
  obtain ⟨w,h⟩ := expand157 σ d hc he
  exact (identify157 σ d hc he).1.symm.trans_lt h.exclude

theorem exclude157_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 489743847699))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (exclude157 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.CrossPair
