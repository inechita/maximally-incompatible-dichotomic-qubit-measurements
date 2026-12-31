import QubitMeasurements.Seven.CubeWinnerWeighted

/-! Keep every equality term in the scalar estimate. This also handles vanishing columns. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

open MarkedPair (ax body axSq bodySq base eta eta_range length_bound norm_parts
  quadratic_identity)

theorem benchmark_pos : 0 < benchmark := by unfold benchmark; positivity

theorem Expansion.form_le (h : Expansion x w) :
    MarkedPair.form (ax x) (body x) (axSq x) (bodySq x) ≤ 1 := by
  have ht := h.parts
  rw [h.charge_zero] at ht
  have he : 0 ≤ eta := by linarith only [eta_range.1]
  have h1 : 0 ≤ 5 * eta / 3 - 1 := by linarith only [eta_range.1]
  unfold MarkedPair.form MarkedPair.coeff
  linarith only [ht,mul_le_mul_of_nonneg_left h.frame_bound he,
    mul_le_mul_of_nonneg_left h.bodies h1]

theorem Expansion.upper (h : Expansion x w) : normSum x ≤ benchmark := by
  apply le_of_sq_le_sq _ benchmark_pos.le
  exact (length_bound x).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.form_le (sq_nonneg benchmark))

theorem Input.upper (h : Input x) : normSum x ≤ benchmark := by
  obtain ⟨w,hw⟩ := h.expand
  exact hw.upper

theorem axis_variance (x : Fin 7 → V3) : ax x ^ 2 / 3 ≤ axSq x := by
  unfold ax axSq
  linarith only [sq_nonneg (‖x 1‖ - ‖x 3‖),sq_nonneg (‖x 1‖ - ‖x 5‖),
    sq_nonneg (‖x 3‖ - ‖x 5‖)]

theorem body_variance (x : Fin 7 → V3) : body x ^ 2 / 4 ≤ bodySq x := by
  unfold body bodySq
  linarith only [sq_nonneg (‖x 0‖ - ‖x 2‖),sq_nonneg (‖x 0‖ - ‖x 4‖),
    sq_nonneg (‖x 0‖ - ‖x 6‖),sq_nonneg (‖x 2‖ - ‖x 4‖),
    sq_nonneg (‖x 2‖ - ‖x 6‖),sq_nonneg (‖x 4‖ - ‖x 6‖)]

theorem equality_terms {A B C D : ℝ} (ht : A+B = benchmark) (hu : MarkedPair.form A B C D ≤ 1)
    (ha : A^2 / 3 ≤ C) (hb : B^2 / 4 ≤ D) :
    4 * √3 * A = 3 * B ∧ C = A^2/3 ∧ D = B^2/4 := by
  have hc : 0 < MarkedPair.coeff := by unfold MarkedPair.coeff; linarith only [eta_range.2]
  have hr : (1:ℝ) < √3 := by
    nlinarith [Real.sqrt_nonneg (3:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hp : 0 < (√3-1)/162 := by linarith only [hr]
  have hq := quadratic_identity A B
  rw [ht] at hq
  have hs := mul_nonneg hp.le (sq_nonneg (4 * √3 * A - 3 * B))
  have hlow : 1 ≤ MarkedPair.form A B (A^2/3) (B^2/4) := by
    apply le_of_mul_le_mul_left _ (pow_pos benchmark_pos 2)
    linarith only [hq,hs]
  have he : C+2*D ≤ A^2/3+2*(B^2/4) := by
    apply le_of_mul_le_mul_left _ hc
    unfold MarkedPair.form at hu hlow
    linarith only [hu,hlow]
  have hC : C = A^2/3 := by linarith only [he,ha,hb]
  have hD : D = B^2/4 := by linarith only [he,ha,hb]
  rw [hC,hD] at hu
  rw [le_antisymm hu hlow, mul_one, sub_self] at hq
  have hz := (mul_eq_zero.mp hq.symm).resolve_left hp.ne'
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hz),hC,hD⟩

end

end QubitSettings.Seven.Census.CubeWinner
