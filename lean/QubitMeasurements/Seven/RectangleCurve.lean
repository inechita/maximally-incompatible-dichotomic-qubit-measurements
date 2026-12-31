import QubitMeasurements.Seven.RectangleRoot

/-! The shift is the unique nonnegative root of a quadratic determined by the contact lengths and the two radial weights. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def intercept (x : Fin 7 → V3) (w : Fin 10 → ℝ) := poleSq x * alpha w / arm x w
def rise (x : Fin 7 → V3) (w : Fin 10 → ℝ) :=
  poleSq x * splitMass w / (widthSq x * arm x w)
def pitch (x : Fin 7 → V3) (w : Fin 10 → ℝ) :=
  w 6 * baseSq x / (splitMass w * w 3)
def test (x : Fin 7 → V3) (w : Fin 10 → ℝ) :=
  curve (baseSq x) (widthSq x) (poleSq x) (intercept x w) (rise x w) (pitch x w)

theorem Input.intercept_bounds (h : Input x w) :
    0 < intercept x w ∧ intercept x w < poleSq x := by
  have hw := h.alpha_pos.trans h.arm_gt
  exact ⟨div_pos (mul_pos h.pole_pos h.alpha_pos) hw,
    (div_lt_iff₀ hw).mpr (mul_lt_mul_of_pos_left h.arm_gt h.pole_pos)⟩

theorem Input.pitch_eq (h : Input x w) : slope w = pitch x w * shift w := by
  have hp := mul_pos h.mass_pos h.positive.2.1
  rw [pitch,div_mul_eq_mul_div,eq_div_iff hp.ne']
  unfold slope baseSq shift alpha
  linarith only [h.singleton.1]

theorem Input.intercept_eq (h : Input x w) :
    reach x w = intercept x w + rise x w * shift w := by
  have hw := h.alpha_pos.trans h.arm_gt
  have hm := h.axis_pos
  unfold intercept rise
  field_simp
  linarith only [h.radial_swing]

theorem Input.root_eq (h : Input x w) : test x w (shift w) = 0 :=
  curve_zero h.pitch_eq h.intercept_eq rfl h.swing_sq

theorem Input.compare (h : Input x w) {z : ℝ} (hz : 0 ≤ z) :
    (test x w z ≤ 0 ↔ z ≤ shift w) ∧ (0 ≤ test x w z ↔ shift w ≤ z) :=
  curve_sign (q := baseSq x) (b := rise x w) (s := pitch x w) h.d_sq
    h.axis_pos h.pole_pos h.intercept_bounds.1 h.intercept_bounds.2 h.shift_pos h.root_eq hz

theorem Input.root_unique (h : Input x w) {z : ℝ} (hz : 0 ≤ z) :
    test x w z = 0 ↔ z = shift w := by
  obtain ⟨hl,hr⟩ := h.compare hz
  exact ⟨fun he => le_antisymm (hl.mp he.le) (hr.mp he.ge),fun he => he.symm ▸ h.root_eq⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
