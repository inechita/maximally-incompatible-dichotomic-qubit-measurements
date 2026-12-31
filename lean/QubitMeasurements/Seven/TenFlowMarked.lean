import QubitMeasurements.Seven.TenHexHinge

/-!
# Reconstruction of the two outer differences in a flow

The vector price includes the component along the marked merged column.
Keep it before projecting. Positivity of the multiplier of row 21 follows
from the lower share in the price theorem, even if the other share is zero.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2400000

variable {x u : Fin 7 → V} {p : Fin 64} {L M : V} {s ξ μ : ℝ}
  {S : Finset (Fin 64)}

/-- The difference of the two unit directions, with the lengths cleared. -/
theorem scaled_difference {a b : ℝ} {y z v w : V}
    (hy : y = a • v) (hz : z = b • w) :
    (2*a*b) • (v-w) = (a+b) • (y-z) + (b-a) • (y+z) := by
  rw [hy,hz]
  module

theorem Ready.flow_scaled (h : Ready x p true L M)
    (hr : Reduced x u S 3 4 p 21 s ξ μ) :
    (2*‖x 3‖*‖x 4‖*μ) • ((x 1-x 2)+(x 5-x 6)) =
      (‖x 3‖+‖x 4‖) • (x 3-x 4) + (‖x 4‖-‖x 3‖) • (x 3+x 4) -
      (2*‖x 3‖*‖x 4‖*ξ) • (x 3-x 4) -
      (2*‖x 3‖*‖x 4‖*(ξ-μ)) • M - (2*‖x 3‖*‖x 4‖*ξ) • x 0 := by
  have he := scaled_difference (hr.dirs.along 3) (hr.dirs.along 4)
  rw [hr.prices.move,h.first,oriented21] at he
  rw [← he]
  module

theorem Ready.flow_prices_pos (h : Ready x p true L M)
    (hr : Reduced x u S 3 4 p 21 s ξ μ) : 0 < ξ ∧ 0 < μ := by
  have hp : 0 < ξ := (add_pos (h.pos 3) (h.pos 4)).trans hr.prices.strict
  exact ⟨hp, by linarith only [hp,hr.prices.low]⟩

/-- All three components of the sum of the two outer differences.
The first price share is allowed to vanish. -/
theorem Ready.flow_vector (h : Ready x p true L M)
    (hr : Reduced x u S 3 4 p 21 s ξ μ) :
    (x 1-x 2)+(x 5-x 6) =
      ((‖x 3‖+‖x 4‖)/(2*‖x 3‖*‖x 4‖*μ) - ξ/μ) • (x 3-x 4) +
      ((‖x 4‖-‖x 3‖)/(2*‖x 3‖*‖x 4‖*μ)) • (x 3+x 4) -
      (ξ/μ-1) • M - (ξ/μ) • x 0 := by
  have hm := (h.flow_prices_pos hr).2
  have ha := h.pos 3
  have hb := h.pos 4
  have hd : 2*‖x 3‖*‖x 4‖*μ ≠ 0 := by positivity
  have h₁ : 2*‖x 3‖*‖x 4‖*μ * ((‖x 3‖+‖x 4‖)/(2*‖x 3‖*‖x 4‖*μ) - ξ/μ) =
      ‖x 3‖+‖x 4‖-2*‖x 3‖*‖x 4‖*ξ := by field_simp
  have h₂ : 2*‖x 3‖*‖x 4‖*μ * ((‖x 4‖-‖x 3‖)/(2*‖x 3‖*‖x 4‖*μ)) =
      ‖x 4‖-‖x 3‖ := by field_simp
  have h₃ : 2*‖x 3‖*‖x 4‖*μ * (ξ/μ-1) = 2*‖x 3‖*‖x 4‖*(ξ-μ) := by
    field_simp
  have h₄ : 2*‖x 3‖*‖x 4‖*μ * (ξ/μ) = 2*‖x 3‖*‖x 4‖*ξ := by
    field_simp
  have inj : Function.Injective (fun y : V => (2*‖x 3‖*‖x 4‖*μ) • y) := by
    intro y z he
    have ht := congrArg (fun v : V => (2*‖x 3‖*‖x 4‖*μ)⁻¹ • v) he
    simpa only [inv_smul_smul₀ hd] using ht
  apply inj
  change (2*‖x 3‖*‖x 4‖*μ) • (_ : V) = (2*‖x 3‖*‖x 4‖*μ) • (_ : V)
  conv_rhs =>
    rw [smul_sub,smul_sub,smul_add,← mul_smul,← mul_smul,← mul_smul,← mul_smul,
      h₁,h₂,h₃,h₄]
  rw [h.flow_scaled hr]
  module

/-- The projection onto the marked merged column, with the second
price share retained on the left. -/
theorem Ready.flow_project (h : Ready x p true L M)
    (hr : Reduced x u S 3 4 p 21 s ξ μ)
    (hi : ¬ Active S 21 3) (hj : Active S 21 4) :
    μ * inner ℝ ((x 1-x 2)+(x 5-x 6)) (x 3+x 4) =
      ξ * ‖x 3‖ * (‖x 4‖-‖x 3‖) := by
  have hl := hr.length
  rw [(hr.flow hi hj).2.1] at hl
  have hm : inner ℝ M (x 3+x 4) = 0 := by
    rw [real_inner_comm]
    exact h.triM.yc
  have ha : inner ℝ (x 0) (x 3+x 4) = 0 := by
    rw [real_inner_comm]
    exact h.triM.yd
  have hd : inner ℝ (x 3-x 4) (x 3+x 4) = ‖x 3‖^2-‖x 4‖^2 := by
    rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm (x 3) (x 4)]
    ring
  have he := congrArg (fun v : V => inner ℝ v (x 3+x 4)) (h.flow_scaled hr)
  simp only [inner_sub_left,inner_add_left] at he
  simp only [real_inner_smul_left,real_inner_self_eq_norm_sq,hm,ha,hd] at he
  apply mul_left_cancel₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
    (h.pos 3)) (h.pos 4)).ne'
  linear_combination he - (‖x 4‖-‖x 3‖)*hl

theorem Ready.flow_n (h : Ready x p true L M)
    (hr : Reduced x u S 3 4 p 21 s ξ μ)
    (hi : ¬ Active S 21 3) (hj : Active S 21 4) :
    inner ℝ ((x 1-x 2)+(x 5-x 6)) (x 3+x 4) =
      (ξ/μ)*‖x 3‖*(‖x 4‖-‖x 3‖) ∧
    0 < inner ℝ ((x 1-x 2)+(x 5-x 6)) (x 3+x 4) := by
  obtain ⟨hξ,hμ⟩ := h.flow_prices_pos hr
  have he := h.flow_project hr hi hj
  constructor
  · apply mul_left_cancel₀ hμ.ne'
    rw [he]
    field_simp
  · apply pos_of_mul_pos_right _ hμ.le
    rw [he]
    exact mul_pos (mul_pos hξ (h.pos 3)) (sub_pos.mpr (hr.flow hi hj).1)

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
