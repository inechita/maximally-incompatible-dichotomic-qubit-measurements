import QubitMeasurements.Seven.MarkedPairPayment

/-! The manuscript quadratic remainder after grouping the three axes and four bodies. -/

namespace QubitSettings.Seven.Census.Thirteen.MarkedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}


def eta : ℝ := (27 * √3 - 30) / 26

def coeff : ℝ := 1 - 4 * eta / 3

def form (A B C D : ℝ) := coeff * (C + 2 * D) + eta / 9 * (2 * A + √3 * B)^2

theorem eta_range : 3/5 < eta ∧ eta < 129/200 := by
  have hp := Real.sqrt_nonneg (3 : ℝ)
  have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ha : (17 : ℝ)/10 < √3 := by nlinarith
  have hb : √3 < (17321 : ℝ)/10000 := by nlinarith
  unfold eta
  constructor <;> linarith

theorem quadratic_identity (A B : ℝ) :
    benchmark^2 * form A B (A^2 / 3) (B^2 / 4) - (A+B)^2 =
      (√3 - 1) / 162 * (4 * √3 * A - 3 * B)^2 := by
  unfold benchmark form coeff eta
  have he : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination
    ((-208*A^2*√3 + 286*A^2 + 108*A*B*(√3)^2 + 744*A*B*√3 + 1404*A*B +
      27*B^2*(√3)^3 + 186*B^2*(√3)^2 + 111*B^2*√3 - 921*B^2) / 2106) * he

theorem length_bound (x : Fin 7 → V3) :
    normSum x ^ 2 ≤ benchmark^2 * form (ax x) (body x) (axSq x) (bodySq x) := by
  have ha : ax x ^ 2 / 3 ≤ axSq x := by
    unfold ax axSq
    linarith only [sq_nonneg (‖x 1‖ - ‖x 3‖),
      sq_nonneg (‖x 1‖ - ‖x 5‖),
      sq_nonneg (‖x 3‖ - ‖x 5‖)]
  have hb : body x ^ 2 / 4 ≤ bodySq x := by
    unfold body bodySq
    linarith only [sq_nonneg (‖x 0‖ - ‖x 2‖),
      sq_nonneg (‖x 0‖ - ‖x 4‖),
      sq_nonneg (‖x 0‖ - ‖x 6‖),
      sq_nonneg (‖x 2‖ - ‖x 4‖),
      sq_nonneg (‖x 2‖ - ‖x 6‖),
      sq_nonneg (‖x 4‖ - ‖x 6‖)]
  have hc : 0 ≤ coeff := by unfold coeff; linarith [eta_range.2]
  have hh : (1:ℝ) ≤ √3 := by nlinarith [Real.sqrt_nonneg (3:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [norm_parts]
  have hq : (ax x + body x)^2 ≤
      benchmark^2 * form (ax x) (body x) (ax x ^ 2 / 3) (body x ^ 2 / 4) := by
    rw [← sub_nonneg,quadratic_identity]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hh) (by norm_num)) (sq_nonneg _)
  apply hq.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold form
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [ha,hb]) hc) le_rfl

theorem scalar_strict {A B C D M d P : ℝ}
    (ht : C + D + 2 * (M+d) = 1) (hh : 2 * M ≤ D) (hd : 0 < d)
    (hf : (2 * A + √3 * B)^2 / 3 + P ≤ 4 * C + 3 * D + 10 * M + 11 * d)
    (hp : 441 * d ≤ 250 * P) : form A B C D < 1 := by
  have he : 0 < eta := by linarith only [eta_range.1]
  have h1 : 0 ≤ 5 * eta / 3 - 1 := by linarith only [eta_range.1]
  have h2 : 0 < 2 - eta / 3 * (11 - 441 / 250) := by linarith only [eta_range.2]
  unfold form coeff
  linarith only [ht,mul_le_mul_of_nonneg_left hf he.le,mul_le_mul_of_nonneg_left hp he.le,
    mul_le_mul_of_nonneg_left hh h1,mul_pos h2 hd]

end

end QubitSettings.Seven.Census.Thirteen.MarkedPair
