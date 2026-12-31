import QubitMeasurements.Seven.RectangleRoutes

/-! The four rows share one six-row budget. Multiply each inequality by its own nonnegative weight before summing. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Omissions

variable {y : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem route1 (hw : ∀ i, 0 ≤ w i) (hy : Scaled y) :
    val1 w ≤ total w*‖y 0+y 2-y 5‖^2 + six w y := by
  have hr := two_routes (total_nonneg hw) (hw 4) (hw 8) (hw 0) (hw 6)
    (y 0+y 2-y 5) (-(y 0-y 3+y 4))
    (-(y 2-y 4-y 5))
    (-(y 0-y 5-y 6))
    (-(y 2-y 3+y 6))
    (y 3) (by abel) (by abel)
  simp only [norm_neg,hy.k] at hr
  have hn := two_nonneg (hw 3) (hw 5) (y 1) (y 3) (y 5) (y 6) (y 4)
  unfold val1 six twoCost
  unfold twoCost at hn
  linarith only [hr,hn]

theorem route7 (hw : ∀ i, 0 ≤ w i) (hy : Scaled y) :
    val7 w ≤ total w*‖y 0+y 1-y 6‖^2 + six w y := by
  have hr := two_routes (total_nonneg hw) (hw 4) (hw 5) (hw 0) (hw 3)
    (y 0+y 1-y 6) (-(y 0-y 3+y 4))
    (-(y 1-y 6-y 4))
    (-(y 0-y 5-y 6))
    (-(y 1-y 3+y 5))
    (y 3) (by abel) (by abel)
  simp only [norm_neg,hy.k] at hr
  have hn := two_nonneg (hw 6) (hw 8) (y 2) (y 3) (y 6) (y 4) (y 5)
  unfold val7 six twoCost
  unfold twoCost at hn
  linarith only [hr,hn]

theorem route9 (hw : ∀ i, 0 ≤ w i) (hy : Scaled y) :
    val9 w ≤ total w*‖y 0-y 2+y 4‖^2 + six w y := by
  have hr := two_routes (total_nonneg hw) (hw 4) (hw 6) (hw 0) (hw 8)
    (y 0-y 2+y 4) (-(y 0-y 3+y 4))
    (y 2-y 3+y 6)
    (-(y 0-y 5-y 6))
    (y 2-y 4-y 5)
    (y 6) (by abel) (by abel)
  simp only [norm_neg,hy.n] at hr
  have hn := two_nonneg (hw 3) (hw 5) (y 1) (y 3) (y 5) (y 6) (y 4)
  unfold val9 six twoCost
  unfold twoCost at hn
  linarith only [hr,hn]

theorem route2 (hw : ∀ i, 0 ≤ w i) (hy : Scaled y) :
    4/3*val2 w ≤ total w*‖y 0+y 4-y 5‖^2 + six w y := by
  have hr := two_routes (total_nonneg hw) (hw 4) (hw 3) (hw 0) (hw 5)
    (y 0+y 4-y 5) (-(y 0-y 3+y 4))
    (y 1-y 3+y 5)
    (-(y 0-y 5-y 6))
    (y 1-y 6-y 4)
    (y 1) (by abel) (by abel)
  simp only [norm_neg,hy.b] at hr
  have hn := two_nonneg (hw 6) (hw 8) (y 2) (y 3) (y 6) (y 4) (y 5)
  unfold val2 six twoCost
  unfold twoCost at hn
  linarith only [hr,hn]

set_option maxHeartbeats 1200000 in
theorem lower (hw : ∀ i, 0 ≤ w i) (hy : Scaled y) :
    minimumCost w ≤ total w * (six w y + four w y) := by
  have h1 := mul_le_mul_of_nonneg_left (route1 hw hy) (hw 1)
  have h7 := mul_le_mul_of_nonneg_left (route7 hw hy) (hw 7)
  have h9 := mul_le_mul_of_nonneg_left (route9 hw hy) (hw 9)
  have h2 := mul_le_mul_of_nonneg_left (route2 hw hy) (hw 2)
  unfold total extra at h1 h7 h9 h2
  unfold minimumCost total extra four
  linarith only [h1,h7,h9,h2]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
