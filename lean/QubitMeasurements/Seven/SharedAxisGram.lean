import QubitMeasurements.Seven.SharedAxisRectangle

/-! Two necessary polynomial equations on the Gram entries. The scale equation keeps the sign test needed to undo its squaring. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


def width (x : Fin 7 → V3) := ‖N x‖^2 - ‖x 0‖^2

def offset (x : Fin 7 → V3) :=
  ‖x 0‖^2 * center x - inner ℝ (x 0) (x 1) * ‖N x‖^2

def scaleError (x : Fin 7 → V3) :=
  offset x ^ 2 - width x ^ 2 * ‖x 0‖^2 * ‖x 1‖^2

def chordError (x : Fin 7 → V3) :=
  (right x - left x)^2 + 4 * left x * right x * ‖D x‖^2 -
    ‖x 1‖^2 * (‖x 0‖^2 - ‖x 1‖^2 - 2 * (left x + right x)) * ‖D x‖^2

theorem Input.width_pos (h : Input x) : 0 < width x := by
  have hn : N x - x 0 ≠ 0 := by
    intro he
    have hc := h.geometry.2.2.2
    rw [center,sub_eq_zero.mp he] at hc
    exact h.obtuse.not_ge ((sq_nonneg _).trans hc.le)
  have hh := pow_pos (norm_pos_iff.mpr hn) 2
  rw [norm_sub_sq_real,h.geometry.1] at hh
  unfold width
  linarith only [hh]

theorem Input.offset_pos (h : Input x) : 0 < offset x := by
  have hh := (sq_nonneg _).trans_lt h.geometry.2.2.2
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg h.obtuse.le
    (sq_nonneg _)).trans_lt (mul_pos (pow_pos h.positive.1 2) hh))

theorem sign_recovery {w a c d : ℝ} (hw : 0 < w) (ha : 0 < a)
    (hc : 0 < c) (hd : 0 < d) :
    a ^ 2 - w ^ 2 * c ^ 2 * d ^ 2 = 0 ↔ w * (c * d) = a := by
  constructor
  · intro he
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (add_pos (mul_pos hw (mul_pos hc hd)) ha).ne'
    linear_combination -he
  · rintro rfl
    ring

theorem Input.scale_iff (h : Input x) :
    scaleError x = 0 ↔ coupling x * ‖N x‖^2 = ‖x 0‖^2 * (payment x + center x) := by
  rw [scaleError,sign_recovery h.width_pos h.offset_pos h.positive.1 h.positive.2]
  unfold width offset coupling payment
  constructor <;> intro he <;> linarith only [he]

theorem Input.pole_sum (h : Input x) : ‖N x‖^2 + ‖D x‖^2 = 1 := by
  obtain ⟨hp,hm⟩ := poles h.pattern
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm
  linarith only [hp,hm]

theorem Input.chord_eq (h : Input x) :
    chordError x = center x ^ 2 * ‖D x‖^2 + tilt x ^ 2 * ‖N x‖^2 -
      payment x ^ 2 * ‖D x‖^2 := by
  rw [h.center_eq,h.tilt_eq,payment,chordError]
  linear_combination -(right x - left x)^2 * h.pole_sum

theorem Input.cross_bound (h : Input x) (ho : normSum x = R 7) :
    left x + right x ≤ ‖x 1‖ * (‖x 0‖ - ‖x 1‖) := by
  have hh := h.mean_le ho
  rw [h.center_eq,payment] at hh
  linarith only [hh]

theorem Input.cross_strict (h : Input x) (ho : normSum x = R 7) :
    left x + right x < ‖x 1‖ * (‖x 0‖ - ‖x 1‖) ↔ left x ≠ right x := by
  have hh := h.correction ho
  rw [h.center_eq,h.tilt_eq,payment] at hh
  have ht := mul_pos (h.coupled ho) h.transverse
  constructor
  · intro he e
    have hp : 0 < ‖x 0‖ * ‖x 1‖ - (‖x 1‖ ^ 2 + left x + right x) := by
      linarith only [he]
    have hq := mul_pos ht hp
    rw [hh,e,sub_self] at hq
    norm_num at hq
  · intro he
    have hp := mul_pos (pow_pos h.positive.1 2) (sq_pos_of_ne_zero (sub_ne_zero.mpr he.symm))
    rw [← hh] at hp
    have hq := pos_of_mul_pos_right hp ht.le
    linarith only [hq]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
