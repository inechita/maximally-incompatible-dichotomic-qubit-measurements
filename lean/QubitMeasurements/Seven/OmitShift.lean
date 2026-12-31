import QubitMeasurements.Seven.OmitTiny

/-! An objective at least the cube score forces a one-sided shift in the axis sum. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def shift (z : Fin 7 → V3) := S z - 1/9
def excess (z : Fin 7 → V3) := 2*D z - ‖common z‖^2
def lengths (z : Fin 7 → V3) := ‖z 0‖ + ‖z 1‖ + ‖z 2‖

theorem root_bounds : 1732/1000 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 2 := by
  constructor <;> nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

variable {z : Fin 7 → V3}

theorem lengths_lower (x : Omissions.Input z) (hl : benchmark ≤ normSum z) :
    Real.sqrt 3 / 3 + 3/4*(shift z + excess z) ≤ lengths z := by
  simp [benchmark,normSum,Fin.sum_univ_succ] at hl
  have hh := body_square x
  unfold Tb at hh
  unfold shift lengths excess
  linarith only [hl,hh,mass x,sq_nonneg (‖z 3‖-1/3),sq_nonneg (‖z 4‖-1/3),
    sq_nonneg (‖z 5‖-1/3),sq_nonneg (‖z 6‖-1/3)]

theorem lengths_upper (z : Fin 7 → V3) : lengths z ^ 2 ≤ 3 * S z := by
  unfold lengths S
  linarith only [sq_nonneg (‖z 0‖-‖z 1‖),sq_nonneg (‖z 1‖-‖z 2‖),sq_nonneg (‖z 2‖-‖z 0‖)]

theorem shift_lower (x : Omissions.Input z) (hl : benchmark ≤ normSum z)
    (hq : 0 ≤ excess z) : 2/5 * excess z ≤ shift z := by
  have h := mul_le_mul_of_nonneg_left (lengths_lower x hl) (Real.sqrt_nonneg 3)
  have hh : Real.sqrt 3 * (shift z + excess z) ≤ 6 * shift z := by
    have hu : lengths z ^ 2 ≤ 3 * (shift z + 1/9) := by
      unfold shift
      linarith only [lengths_upper z]
    linarith only [hu,h,sq_nonneg (lengths z - Real.sqrt 3 / 3),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hs : 0 ≤ shift z := nonneg_of_mul_nonneg_right
    (show 0 ≤ (6 - Real.sqrt 3)*shift z by
      linarith only [hh,mul_nonneg (Real.sqrt_nonneg 3) hq]) (by linarith only [root_bounds.2])
  linarith only [hq,hh,mul_le_mul_of_nonneg_right root_bounds.1 (add_nonneg hs hq)]

theorem length_cap {a b c : ℝ} (hl : 577/1000 ≤ a+b+c)
    (hh : a^2+b^2+c^2 ≤ 133/1000) : a ≤ 33/100 := by
  linarith only [hl,hh,sq_nonneg (a-33/100),sq_nonneg (b-247/2000),sq_nonneg (c-247/2000)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
