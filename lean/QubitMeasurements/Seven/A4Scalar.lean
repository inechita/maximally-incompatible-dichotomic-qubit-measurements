import QubitMeasurements.Seven.A4Difference

/-!
# Scalar form of the frame discrepancy

Use only the Gram of the two marked directions and their contrast.
The computation works even for collinear directions. Only the length
of the contrast is divided out, after proving it is positive.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

def angle (x : Fin 7 → V3) (p : ℝ) :=
  ‖x 0‖ * total x p / (2 * (1 - ‖x 3‖ ^ 2))

def overlap (x : Fin 7 → V3) (p : ℝ) := 4 * ‖x 0‖ * ‖x 1‖ * angle x p

def penalty (x : Fin 7 → V3) (p : ℝ) :=
  4 * loss x ^ 2 / 3 + 4 * overlap x p * (1 - angle x p) * loss x / ‖x 0 - x 1‖

theorem scalar_difference (a b c g l r : ℝ) (hg : 0 < g)
    (h : g ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * c)
    (hl : g * l = a - b * c) (hr : g * r = a * c - b) :
    2 * (a ^ 2 + b ^ 2 + g ^ 2 + 2 * a * b * c ^ 2 - 2 * a * g * l ^ 2 -
      2 * b * g * r ^ 2 - (a + b - g) ^ 2 / 3) =
    4 * (a + b - g) ^ 2 / 3 +
      4 * (4 * a * b * ((1 + c) / 2)) * (1 - (1 + c) / 2) * (a + b - g) / g := by
  have h1 := congrArg (fun y : ℝ => y ^ 2) hl
  have h2 := congrArg (fun y : ℝ => y ^ 2) hr
  apply mul_left_cancel₀ hg.ne'
  rw [mul_add g (4 * _ / 3), mul_div_cancel₀ _ hg.ne']
  linear_combination 4 * (a + b) * h - 4 * a * h1 - 4 * b * h2

theorem discrepancy_eq {x u : Fin 7 → V3} {v : Fin 6 → V3} {k p : ℝ}
    (h : Stationary x u k p) (hv : Directions (merged x) v) :
    discrepancy x u v = penalty x p := by
  have hy : x 0 - x 1 = ‖x 0 - x 1‖ • v 0 := hv.along 0
  have hi (i : Fin 7) (w : V3) :
      inner ℝ w (x i) = ‖x i‖ * inner ℝ w (u i) := by
    rw [← real_inner_smul_right, ← h.unit.along]
  have hvv (i : Fin 7) : ‖x 0 - x 1‖ * inner ℝ (u i) (v 0) =
      ‖x 0‖ * inner ℝ (u i) (u 0) - ‖x 1‖ * inner ℝ (u i) (u 1) := by
    rw [← real_inner_smul_right, ← hy, inner_sub_right, hi, hi]
  have hl := hvv 0
  have hr := hvv 1
  rw [real_inner_self_eq_norm_sq, h.unit.unit, one_pow, mul_one] at hl hr
  rw [real_inner_comm (u 0) (u 1)] at hr
  have ha : angle x p = (1 + inner ℝ (u 0) (u 1)) / 2 := by
    rw [angle, ← h.components.2, norm_add_sq_real, h.unit.unit, h.unit.unit]
    ring
  have hg : ‖x 0 - x 1‖ ^ 2 =
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 - 2 * ‖x 0‖ * ‖x 1‖ * inner ℝ (u 0) (u 1) := by
    have e : ‖x 0 - x 1‖ ^ 2 = pairLength x ^ 2 - overlap x p := h.contrast
    rw [e, overlap, ha, pairLength]
    ring
  rw [difference_square h.unit hv, penalty, overlap, ha, loss, pairLength,
    ← scalar_difference _ _ _ _ _ _ h.g_pos hg hl hr]
  simp [Fin.sum_univ_three, signedLengths, three, h.unit.unit, hv.unit, real_inner_comm (u 0) (u 1), real_inner_comm (u 0) (v 0),
    real_inner_comm (u 1) (v 0)]
  ring

end

end QubitSettings.Seven.Census.Thirteen.A4
