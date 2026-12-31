import QubitMeasurements.Seven.SharedAxisPlane

/-! Resolve a dependent Gram minor on the positive quadrant of the two axes. The sign of the projected coordinate is derived strictly and survives every allowed orientation. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


theorem quadrant {a b p z y : V3}
    (hab : inner ℝ a b = 0) (hap : inner ℝ a p = 0) (hbp : inner ℝ b p = 0)
    (hp : p ≠ 0) (hy : inner ℝ p y = 0)
    (ha : 0 < inner ℝ a z) (hb : 0 < inner ℝ b z)
    (hu : 0 < inner ℝ a y) (hv : 0 < inner ℝ b y) : 0 < inner ℝ z y := by
  have aa : 0 < ‖a‖^2 := by
    apply pow_pos
    apply norm_pos_iff.mpr
    intro h
    rw [h,inner_zero_left] at ha
    exact lt_irrefl _ ha
  have bb : 0 < ‖b‖^2 := by
    apply pow_pos
    apply norm_pos_iff.mpr
    intro h
    rw [h,inner_zero_left] at hb
    exact lt_irrefl _ hb
  have pp := pow_pos (norm_pos_iff.mpr hp) 2
  have he := Rectangle.resolve_three hab hap hbp z y
  rw [hy,mul_zero,add_zero] at he
  apply pos_of_mul_pos_right _ (mul_pos (mul_pos aa bb) pp).le
  rw [he]
  exact add_pos (mul_pos (mul_pos (mul_pos bb pp) ha) hu)
    (mul_pos (mul_pos (mul_pos aa pp) hb) hv)

variable {w : Fin 10 → ℝ}

theorem Expansion.minor (h : Expansion x w) :
    mass x w * depth x < reach x * (w 7 - w 9) := by
  let y := mass x w • chord x + reach x • x 6
  have ht := h.reach_pos
  have hs := h.mass_pos
  have hn : pole x ≠ 0 := by
    intro he
    rw [reach,he,inner_zero_left] at ht
    exact lt_irrefl _ ht
  have hy : inner ℝ (pole x) y = 0 := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      h.pole_last,← reach]
    ring
  have ha : 0 < inner ℝ (x 4) y := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm (chord x) (x 4),
      ← left,h.entries.g46]
    exact add_pos_of_pos_of_nonneg (mul_pos hs h.toInput.cross_pos.1)
      (mul_nonneg ht.le (add_nonneg (h.pos _) (h.pos _)))
  have hb : 0 < inner ℝ (x 5) y := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm (chord x) (x 5),
      ← right,h.entries.g56]
    exact add_pos_of_pos_of_nonneg (mul_pos hs h.toInput.cross_pos.2)
      (mul_nonneg ht.le (add_nonneg (h.pos _) (h.pos _)))
  have hm := quadrant (z := x 0) h.entries.g45 h.entries.axes.1 h.entries.axes.2 hn hy
    (by rw [real_inner_comm,h.entries.g04]; exact h.positive_m)
    (by rw [real_inner_comm,h.entries.g05]; exact h.positive_n) ha hb
  unfold y at hm
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,chord,inner_sub_right,
    real_inner_self_eq_norm_sq,h.entries.g06] at hm
  unfold depth
  linarith only [hm]

theorem Expansion.signed_pos (h : Expansion x w) : w 9 < w 7 :=
  sub_pos.mp (pos_of_mul_pos_right ((mul_pos h.mass_pos h.toInput.depth_pos).trans h.minor)
    h.reach_pos.le)
def factor (x : Fin 7 → V3) := ‖x 0‖ ^ 2 + payment x - 2 * coupling x

theorem Input.factor_pos (h : Input x) (hn : Necessary x) : 0 < factor x := by
  have he := mul_lt_mul_of_pos_left hn.shorter h.positive.1
  unfold factor coupling payment
  linarith only [he,h.obtuse]

theorem Expansion.gradient_last (h : Expansion x w) (hn : Necessary x) :
    factor x * ‖D x‖^2 * (w 7-w 9) =
      coupling x * ‖D x‖^2 * mass x w + ‖x 0‖^2 * (w 4-w 1) * (w 0-w 8) := by
  have g := h.entries
  have hn6 : inner ℝ (N x) (x 6) = 2*(w 7-w 9) + mass x w := by
    simp only [N,inner_add_left,g.g06,g.g16,g.g46,g.g56,real_inner_self_eq_norm_sq,mass]
    ring
  have hd6 : inner ℝ (D x) (x 6) = w 0 - w 8 := by
    rw [D,inner_add_left,g.g26,g.g36]
    ring
  have ht := hn.normal (x 6)
  rw [hn6,hd6,h.toInput.tilt_eq,g.cross.1,g.cross.2,grad,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,g.g06,g.g16] at ht
  unfold factor payment
  linarith only [ht]

theorem Expansion.signed_cut (h : Expansion x w) (hn : Necessary x) :
    factor x * ‖D x‖^2 * (mass x w * depth x) <
    reach x * (coupling x * ‖D x‖^2 * mass x w + ‖x 0‖^2 * (w 4-w 1) * (w 0-w 8)) := by
  rw [← h.gradient_last hn,mul_left_comm (reach x)]
  exact mul_lt_mul_of_pos_left h.minor (mul_pos (h.toInput.factor_pos hn) h.toInput.transverse)

theorem Expansion.opposing (h : Expansion x w) (hn : Necessary x)
    (hs : (w 4-w 1) * (w 0-w 8) ≤ 0) :
    factor x * depth x < coupling x * reach x := by
  have ht := h.signed_cut hn
  have he := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg h.reach_pos.le (sq_nonneg ‖x 0‖)) hs
  apply lt_of_mul_lt_mul_right _ (mul_pos h.toInput.transverse h.mass_pos).le
  linarith only [ht,he]

theorem Expansion.price (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 0‖^2 * |w 4-w 1| ≤ coupling x * ‖D x‖^2 := by
  have hi := h.toInput
  have hu := (hi.payment_range ho).2
  rw [northPrice,southPrice,inner_add_left,inner_sub_left,← center,← tilt] at hu
  have he : payment x - center x ≤ |tilt x| := by
    rcases le_max_iff.mp hu with he|he
    · linarith only [he,le_abs_self (tilt x)]
    · linarith only [he,neg_le_abs (tilt x)]
  rw [← h.entries.cross.1,← h.entries.cross.2,← hi.tilt_eq]
  have hp := mul_pos (hi.coupled ho) hi.transverse
  by_cases ht : tilt x = 0
  · rw [ht,abs_zero,mul_zero]
    exact hp.le
  apply le_of_mul_le_mul_right _ (abs_pos.mpr ht)
  rw [mul_assoc,← sq,sq_abs,← hi.correction ho]
  exact mul_le_mul_of_nonneg_left he hp.le

theorem Expansion.symmetric_cut (h : Expansion x w) (ho : normSum x = R 7) :
    factor x * depth x < 2 * coupling x * reach x := by
  have hi := h.toInput
  have hh : |w 0 - w 8| ≤ mass x w := by
    unfold mass
    apply abs_le.mpr
    constructor <;> linarith only [h.pos 0,h.pos 8,h.pos 9,hi.last_pos]
  have he : ‖x 0‖^2 * (w 4-w 1) * (w 0-w 8) ≤ coupling x * ‖D x‖^2 * mass x w := by
    calc
      _ ≤ |‖x 0‖^2 * (w 4-w 1) * (w 0-w 8)| := le_abs_self _
      _ = ‖x 0‖^2 * |w 4-w 1| * |w 0-w 8| := by rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
      _ ≤ _ := mul_le_mul (h.price ho) hh (abs_nonneg _) (mul_pos (hi.coupled ho) hi.transverse).le
  apply lt_of_mul_lt_mul_right _ (mul_pos hi.transverse h.mass_pos).le
  linarith only [h.signed_cut (hi.necessary ho),mul_le_mul_of_nonneg_left he h.reach_pos.le]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
