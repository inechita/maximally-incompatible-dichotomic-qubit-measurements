import QubitMeasurements.Seven.DoubleTriangles

/-! Rank three and a coordinate-free identity for the sum of two lengths. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {y c D X N V R E : V3}

theorem Tri.gram (h : Tri y c D) (u : V3) :
    ‖y‖^2 * ‖c‖^2 * ‖D‖^2 * ‖u‖^2 =
      ‖c‖^2 * ‖D‖^2 * inner ℝ y u ^ 2 +
      ‖y‖^2 * ‖D‖^2 * inner ℝ c u ^ 2 +
      ‖y‖^2 * ‖c‖^2 * inner ℝ D u ^ 2 := by
  have he := cross_minor_zero ![y,c,D,u] ![y,c,D,u]
  rw [Minor.expand] at he
  simp [Minor.two, real_inner_comm y c, real_inner_comm y D, real_inner_comm c D,
    real_inner_comm y u, real_inner_comm c u, real_inner_comm D u, h.yc,h.yd,h.cd] at he
  linarith only [he]

theorem pair_product (u v : V3) :
    ((‖u‖ + ‖v‖)^2 - ‖u + v‖^2) * ((‖u‖ + ‖v‖)^2 - ‖v - u‖^2) =
      ‖u + v‖^2 * ‖v - u‖^2 - inner ℝ (u + v) (v - u) ^ 2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_right,
    inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm u v]
  ring

theorem Tri.projections (h : Tri y c D) (u : V3) (ha : 0 < ‖y‖) (hc : 0 < ‖c‖)
    {p q : ℝ} (hp : ‖y‖ * p = |inner ℝ y u|) (hq : ‖c‖ * q = |inner ℝ c u|) :
    ‖D‖^2 * ‖u‖^2 - inner ℝ D u ^ 2 = ‖D‖^2 * (p^2 + q^2) := by
  have ep := congrArg (fun t : ℝ => t^2) hp
  have eq := congrArg (fun t : ℝ => t^2) hq
  simp only [sq_abs,mul_pow] at ep eq
  have g := h.gram u
  rw [← ep,← eq] at g
  apply mul_left_cancel₀ (show ‖y‖^2 * ‖c‖^2 ≠ 0 by positivity)
  linarith only [g]

end

end QubitSettings.Seven.Census.Thirteen.Doubled
