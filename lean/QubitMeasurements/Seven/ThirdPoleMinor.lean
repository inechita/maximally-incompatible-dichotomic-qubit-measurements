import QubitMeasurements.Seven.ThirdPoleGeometry

/-! A strict dependent minor and the corrected pole radius, with all signs from the native entries. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open SharedAxis (N D chord left right bridge pole depth reach coupling payment
  tailTrace sideTrace tailSum sum_split)

variable {w : Fin 11 → ℝ}

theorem Expansion.minor (h : Expansion x w) :
    cost x w * depth x < reach x * w 7 := by
  let y := cost x w • chord x + reach x • x 6
  have ht := h.reach_pos
  have hs := h.cost_pos
  have hy : inner ℝ (pole x) y = 0 := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,h.pole_last,← reach]
    ring
  have ha : 0 < inner ℝ (x 4) y := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm (chord x) (x 4),
      ← left,h.entries.g46]
    exact add_pos_of_pos_of_nonneg (mul_pos hs h.cross_pos.1)
      (mul_nonneg ht.le (add_nonneg (add_nonneg (h.pos _) (h.pos _)) (h.pos _)))
  have hb : 0 < inner ℝ (x 5) y := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm (chord x) (x 5),
      ← right,h.entries.g56]
    exact add_pos_of_pos_of_nonneg (mul_pos hs h.cross_pos.2)
      (mul_nonneg ht.le (add_nonneg (add_nonneg (h.pos _) (h.pos _)) (h.pos _)))
  have hp : inner ℝ (x 0) (pole x) < 0 := by
    rw [pole,chord,inner_sub_right,inner_add_right,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,h.entries.g02,h.entries.g03,h.entries.g06]
    linarith only [h.obtuse,h.pos 3,h.pos 10,h.pos 7,sq_nonneg ‖x 0‖]
  have hm := obtuse_minor h.entries.g05
    (h.entries.g04.symm ▸ h.axis_signs.1 : 0 < inner ℝ (x 0) (x 4))
    (by rw [real_inner_comm]; exact h.side) hp
    (by rw [h.entries.axes.2]; exact h.axis_signs.2)
    (by rw [h.entries.axes.1]; exact h.axis_signs.2) hy hb ha
  unfold y at hm
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,chord,inner_sub_right,
    real_inner_self_eq_norm_sq,h.entries.g06] at hm
  unfold depth
  linarith only [hm]

theorem Expansion.depth_pos (h : Expansion x w) : 0 < depth x :=
  sub_pos.mpr (h.obtuse.trans_le (sq_nonneg _))

theorem Expansion.component (h : Expansion x w) : 0 < w 7 :=
  pos_of_mul_pos_right ((mul_pos h.cost_pos h.depth_pos).trans h.minor) h.reach_pos.le

theorem Expansion.radius_balance (h : Expansion x w) :
    ‖chord x‖^2 + ‖D x‖^2 + 2*(left x + right x) + ‖x 6‖^2 + 2*tax w - 2*offset w =
      1 - sideTrace x := by
  have hu : ‖N x - x 0 - x 0‖^2 = ‖N x‖^2 := by
    rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,h.toInput.geometry.1,
      real_inner_self_eq_norm_sq]
    ring
  rw [show N x - x 0 - x 0 = chord x + (x 4 + x 5) + x 6 by unfold N chord; abel,
    norm_add_sq_real,norm_add_sq_real,norm_add_sq_real,inner_add_left,inner_add_left,
    h.toInput.rectangle.2.1,h.entries.g45,h.entries.g46,h.entries.g56,inner_add_right,
    ← left,← right] at hu
  unfold tax offset sideTrace
  linarith only [hu,h.toInput.pole_sum]

theorem Expansion.balance (h : Expansion x w) :
    1 = tailTrace x + (left x + right x) + reach x + 2*tax w := by
  have hr := h.radius_balance
  rw [D,norm_add_sq_real] at hr
  rw [tailTrace,h.entries.reach_eq]
  linarith only [hr]

theorem Expansion.pole_sq (h : Expansion x w) :
    ‖pole x‖^2 = 1 - sideTrace x - 2*offset w := by
  have ht := h.entries.reach_eq
  rw [reach,real_inner_comm,pole,inner_sub_right,inner_add_right,inner_sub_right,
    h.toInput.rectangle.2.1,real_inner_self_eq_norm_sq] at ht
  have hr := h.radius_balance
  rw [D,norm_add_sq_real] at hr
  rw [pole,norm_sub_sq_real,norm_add_sq_real,norm_sub_sq_real,inner_sub_left,
    inner_add_left,inner_sub_left,h.toInput.rectangle.2.1,h.entries.g26,h.entries.g36]
  unfold tax at hr
  linarith only [ht,hr]

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
