import QubitMeasurements.Seven.OmitCoordinates

/-! Two independent matched heights give a lower bound for the corresponding mixed inner product. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {A B C U V W H : V3} {d e f : ℝ}

theorem product_floor {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 8375/10000+a^2 ≤ x^2) (hy : 8375/10000+b^2 ≤ y^2)
    (hp : 0 ≤ x) (hq : 0 ≤ y) :
    8375/10000+a*b ≤ x*y := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  linarith only [mul_le_mul hx hy (by positivity) (sq_nonneg _),sq_nonneg (a-b)]

theorem Block.mixed_floor (h : Block A B C U V W d e f 47) :
    8375/10000*rho B C + 915/1000*‖A‖*(rho C A+rho A B) ≤ inner ℝ V W-d := by
  have he := product_floor (norm_nonneg _) (norm_nonneg _) h.turn.height.1
    h.turn.turn.height.1 h.turn.proj.1 h.turn.turn.proj.1
  linarith only [h.pair,h.identity,mul_le_mul_of_nonneg_right he h.rates.1,
    mul_le_mul_of_nonneg_right h.turn.height.2.1 (mul_nonneg (norm_nonneg A) h.turn.turn.rates.1),
    mul_le_mul_of_nonneg_right h.turn.turn.height.2.1 (mul_nonneg (norm_nonneg A) h.turn.rates.1)]

theorem Block.cross_mass (h : Block A B C U V W d e f 47)
    (hh : inner ℝ (A+U) H = inner ℝ (B+V) (C+W)) :
    inner ℝ (A+U) H = inner ℝ V W-d+e+f := by
  rw [hh,inner_add_left,inner_add_right,inner_add_right,h.first.angle,h.second.next,
    real_inner_comm W B,h.third.last]
  ring

theorem Block.large (h : Block A B C U V W d e f 47)
    (hy : ‖B‖ ≤ 31/100) (hz : ‖C‖ ≤ 31/100)
    (hh : inner ℝ (A+U) H = inner ℝ (B+V) (C+W)) :
    10*d+39/10*(e+f) ≤ inner ℝ (A+U) H := by
  have hbc : ‖B‖*‖C‖ ≤ 7/100 := by
    linarith only [h.trace,sq_nonneg (‖B‖-‖C‖),sq_nonneg ‖A‖]
  have hb := mul_le_mul_of_nonneg_left hy (mul_nonneg (norm_nonneg A) h.turn.turn.rates.1)
  have hc := mul_le_mul_of_nonneg_left hz (mul_nonneg (norm_nonneg A) h.turn.rates.1)
  linarith only [h.mixed_floor,h.identity,h.turn.identity,h.turn.turn.identity,h.cross_mass hh,
    mul_le_mul_of_nonneg_right hbc h.rates.1,hb,hc,h.rates.1,
    mul_nonneg (norm_nonneg A) h.turn.rates.1,mul_nonneg (norm_nonneg A) h.turn.turn.rates.1]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
