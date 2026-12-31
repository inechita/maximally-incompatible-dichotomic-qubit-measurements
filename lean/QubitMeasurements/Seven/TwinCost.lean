import QubitMeasurements.Seven.TwinFlip

/-! The charged terms enter both frame budgets with the same positive weight. Retaining both endpoints gives the full A4 scalar test. -/

namespace QubitSettings.Seven.Census.Thirteen.Twin

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

variable {x u : Fin 7 → V3} {w : Fin 12 → ℝ} {p : ℝ} {v : Fin 6 → V3}

theorem compare_image {m : V3} {k a : ℝ} (hg : Geometry x k)
    (he : inner ℝ m (omitted x) = -a) :
    a^2/(1 - 8*k) ≤ ‖m‖^2 := by
  rw [div_le_iff₀ hg.missing_pos, ← hg.missing_sq, ← mul_pow, ← neg_sq a, ← he]
  exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))

theorem Input.full_cost (h : Input x w) (hu : Directions x u) :
    2 * errorSq x u + 2 * w 5 * (originalBracket x (w 5) ^ 2 / (1 - 8*w 5)) ≤
      originalBudget x := by
  apply le_trans _ (frame_bound hu long fullRay w full_fits h.pos h.slack 5)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (compare_image h.geometry (project_full hu h.pattern h.geometry)) (mul_nonneg (by norm_num) (h.pos 5)))

theorem Input.short_cost (h : Input x w) (hv : Directions (merged x) v) :
    2 * errorSq (merged x) v + 2 * w 5 * (bracket x (w 5) ^ 2 / (1 - 8*w 5)) ≤
      budget (merged x) := by
  apply le_trans _ (frame_bound hv short shortRay w short_fits h.pos h.restrict 5)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (compare_image h.geometry (project_short h.pattern h.geometry hv)) (mul_nonneg (by norm_num) (h.pos 5)))

theorem Input.coupled (h : Input x w) (hs : Stationary x u (w 5) p)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ testValue x (w 5) p t := by
  obtain ⟨v,hv⟩ := directions_exist (merged x)
  have hm := h.short_cost hv
  have ho := h.full_cost hs.unit
  have hh := blend x u v t
  rw [discrepancy_eq hs hv] at hh
  apply sub_nonneg.mpr
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hm) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ho) ht.1))

end

end QubitSettings.Seven.Census.Thirteen.Twin
