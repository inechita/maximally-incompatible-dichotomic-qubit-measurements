import QubitMeasurements.Seven.A4Scalar

/-!
# Coupling the two exact frame costs

For this key the residual inequality retains the actual lengths of
all four common columns and charges the marked triple on each side.
The parameter includes both endpoints.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation

theorem blend (x u : Fin 7 → V3) (v : Fin 6 → V3) (t : ℝ) :
    t * (1 - t) * discrepancy x u v ≤
      (1 - t) * (2 * errorSq (merged x) v) + t * (2 * errorSq x u) := by
  change t * (1 - t) * (2 * ∑ a, ∑ b, (centered x u a b - centered (merged x) v a b) ^ 2) ≤
    (1 - t) * (2 * ∑ a, ∑ b, centered (merged x) v a b ^ 2) +
      t * (2 * ∑ a, ∑ b, centered x u a b ^ 2)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  linarith only [sq_nonneg (t * centered x u a b + (1 - t) * centered (merged x) v a b)]

def testValue (x : Fin 7 → V3) (k p t : ℝ) :=
  (1 - t) * (budget (merged x) - 2 * k * (bracket x k ^ 2 / (1 - 8 * k))) +
  t * (originalBudget x - 2 * k * (originalBracket x k ^ 2 / (1 - 8 * k))) -
  t * (1 - t) * penalty x p

theorem coupled {x u : Fin 7 → V3} {p : ℝ} {w : Fin 5 → ℝ}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (retained 1 606823))
    (hs : Stationary x u (w 1) p) (hw : ∀ a, 0 ≤ w a) (hd : Decomposition x w)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ testValue x (w 1) p t := by
  obtain ⟨v,hv⟩ := directions_exist (merged x)
  have hm := missing_bound he hs.toGeometry hd hw hv
  have ho := original_bound hs.unit hc he hs.toGeometry
  have h := blend x u v t
  rw [discrepancy_eq hs hv] at h
  apply sub_nonneg.mpr
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hm) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ho) ht.1))

end

end QubitSettings.Seven.Census.Thirteen.A4
