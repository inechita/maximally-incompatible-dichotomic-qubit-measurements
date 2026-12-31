import QubitMeasurements.MainResults
import QubitMeasurements.Seven.Bloch
import QubitMeasurements.Seven.Deletion
import QubitMeasurements.Seven.Discount
import QubitMeasurements.Seven.Examples
import QubitMeasurements.Seven.Literal
import QubitMeasurements.Seven.Orbit
import QubitMeasurements.Seven.Parent
import QubitMeasurements.Seven.Rank

/-!
# A first reduction for seven vectors

The cube gives a lower bound on the radius and an upper bound on the universal
visibility in Bloch coordinates. No upper bound on the radius is used here.
-/

namespace QubitSettings.Seven

local notation "E" => EuclideanSpace ℝ (Fin 3)

theorem six_lt_benchmark : R 6 < benchmark := by
  rw [R_six]
  have h₁ : √(10 : ℝ) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h₂ : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h₃ : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg _
  have h₄ : (0 : ℝ) < √10 := by positivity
  refine lt_trans (b := (19 : ℝ) / 10) ?_ ?_
  · rw [div_lt_iff₀ h₄]
    nlinarith
  · unfold benchmark
    nlinarith

theorem deletion_gap : R 6 < R 7 :=
  six_lt_benchmark.trans_le benchmark_le_R

/-- Every maximizing tuple has seven nonzero columns, including all ties. -/
theorem nonzero_of_optimal {x : Fin 7 → E} (hx : maxSignedSum x ≤ 1)
    (hl : normSum x = R 7) (j : Fin 7) : x j ≠ 0 :=
  ne_zero_of_gap deletion_gap hx hl j

/-- A uniform strict loss for a discount on just one slot. -/
theorem discount {t : Fin 7 → ℝ} (ht : ∀ i, t i ≤ 1) (j : Fin 7)
    (hj : 0 ≤ t j) (hstrict : t j < 1) :
    ∃ b < R 7, ∀ x : Fin 7 → E, maxSignedSum x ≤ 1 → ∑ i, t i * ‖x i‖ ≤ b := by
  refine ⟨t j * R 7 + (1 - t j) * R 6, ?_, fun _ hc => weighted_deletion hc ht j hj⟩
  linarith only [mul_pos (sub_pos.mpr hstrict) (sub_pos.mpr deletion_gap)]

/-- The nonsharp comparison is uniform in the capped tuple and persists
strictly above the reciprocal radius. It precedes the parent construction. -/
theorem nonsharp_slack {a : Fin 7 → ℝ} {r : Fin 7 → E} (he : Bloch.Binary a r)
    (j : Fin 7) (hj : ¬ (a j = 0 ∧ ‖r j‖ = 1)) :
    ∃ η ∈ Set.Ioo (R 7)⁻¹ 1, ∀ x : Fin 7 → E, maxSignedSum x ≤ 1 →
      η * (∑ i, Bloch.factor a r η i * ‖x i‖) < 1 :=
  Bloch.slack_of_gap deletion_gap he j hj

/-- The normalized dual support is witnessed by a sharp tuple.
Only compatibility of sharp tuples is needed for this necessary bound. -/
theorem sharp_necessary {η : ℝ}
    (h : ∀ u : Fin 7 → E, (∀ i, ‖u i‖ = 1) → Bloch.Compatible η 0 u) :
    η * R 7 ≤ 1 := by
  obtain ⟨x,hx,hl⟩ := (isGreatest_R 7).1
  have hu (i) : ‖Bloch.direction x i‖ = 1 :=
    Bloch.direction_unit (nonzero_of_optimal hx hl i)
  simpa only [hl] using Bloch.direction_bound hx (h _ hu)

/-- The missing global inequality need only be checked on maximizers.
This equivalence does not discharge that inequality. -/
theorem value_iff :
    R 7 = 4 / 3 + 1 / √3 ↔
    ∀ x : Fin 7 → E, maxSignedSum x ≤ 1 → normSum x = R 7 → normSum x ≤ benchmark := by
  constructor
  · intro h x _ hl
    exact (hl.trans (h.trans benchmark_eq.symm)).le
  · intro h
    obtain ⟨x,hx,hl⟩ := (isGreatest_R 7).1
    exact (le_antisymm (hl.symm.trans_le (h x hx hl)) benchmark_le_R).trans benchmark_eq

end QubitSettings.Seven
