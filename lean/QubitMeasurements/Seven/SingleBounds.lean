import QubitMeasurements.Seven.TwinResults

/-! The merged frame inequality contradicts the cost of a single exceptional contact. -/

namespace QubitSettings.Seven.Census.Thirteen.Single

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

theorem incompatible {f g t : ℝ} (hf : 0 < f) (hu : f ≤ 4/5)
    (hg : 0 ≤ g) (hs : 191/100 ≤ f + t)
    (hG : f^2 - f^4/4 ≤ g^2)
    (hc : g^2 + t^2/5 + 2/3*(g+t)^2 ≤ 3) : False := by
  have h9 : 9/10*f ≤ g := by
    by_contra! hn
    linarith only [hG,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le hu 2) (sq_nonneg f),
      pow_lt_pow_left₀ hn hg (by decide : (2 : ℕ) ≠ 0),sq_nonneg f]
  have h3 : f-g ≤ 135/1000*f^3 := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hf hg : 0 < f+g)
    linarith only [hG,mul_le_mul_of_nonneg_right h9 (pow_nonneg hf.le 3),pow_nonneg hf.le 4]
  have ht : (191/100-f)^2 ≤ t^2 :=
    pow_le_pow_left₀ (by linarith only [hu]) (by linarith only [hs]) 2
  have hl : (191/100)^2 - 2*(191/100)*(135/1000*f^3) ≤ (g+t)^2 := by
    linarith only [hs,h3,sq_nonneg (t+g-191/100)]
  have hp : 0 < f^2 + (191/100-f)^2/5 + 2/3*(191/100)^2 - 3 - 55/100*f^3 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (f-47/100)),
      sq_nonneg (f-46/100),sq_nonneg (f-48/100)]
  linarith only [hp,ht,hl,hc,hG,pow_nonneg hf.le 3,
    mul_le_mul_of_nonneg_right hu (pow_nonneg hf.le 3)]

end

end QubitSettings.Seven.Census.Thirteen.Single
