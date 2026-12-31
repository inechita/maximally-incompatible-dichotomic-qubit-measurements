import QubitMeasurements.Seven.OmitShift

/-! A common affine lower support for the axial cost with an explicit transverse error. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def price (t : ℝ) := 8*Real.sqrt 3 / 15 - 54/100*t

theorem price_est {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 22/1000) :
    9/10 ≤ price t ∧ price t ^ 2 ≤ 24/25 * (1 - (t+1/9)) := by
  unfold price
  constructor
  · linarith only [hu,root_bounds.1]
  · linarith only [ht,mul_le_mul_of_nonneg_right root_bounds.1 ht,
      mul_le_mul_of_nonneg_right hu ht,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem lower_cost {t a d J X : ℝ} (ht : 0 ≤ t) (hu : t ≤ 22/1000)
    (ha : 0 ≤ a) (hb : a ≤ 33/100) (hd : 0 ≤ d) (hj : 0 ≤ J)
    (hx : 9/10 ≤ X) (he : X^2 + J = 1 - (t+1/9) + a^2 - 2*d) :
    2*price t*a + 2/5*a^2 ≤ 2*a*X + 3/8*(2*d+J) := by
  obtain ⟨hc,hc'⟩ := price_est ht hu
  rcases le_total (price t + a/5) X with h|h
  · linarith only [hd,hj,mul_le_mul_of_nonneg_left h ha]
  · have hh : 0 ≤ 3/8 * (X + price t + a/5) - 2*a := by linarith only [hx,hc,ha,hb]
    linarith only [mul_nonneg (sub_nonneg.mpr h) hh,he,hc',
      sq_nonneg (price t - 24/5*a)]

theorem Tight.cost {A B C U : V3} {d L t : ℝ} (h : Tight A B C U d L)
    (ht : 0 ≤ t) (he : t = ‖A‖^2 + ‖B‖^2 + ‖C‖^2 - 1/9)
    (hs : 577/1000 ≤ ‖A‖ + ‖B‖ + ‖C‖) :
    2*price t*‖A‖ + 2/5*‖A‖^2 ≤ 2*inner ℝ A U + 3/8*(2*d+L/80) := by
  have hl : 0 < L := by linarith only [h.paid,h.nextA,h.lastA,h.total]
  have hj : ‖err A U‖^2 ≤ L/80 := by
    linarith only [hl,pow_le_pow_left₀ (norm_nonneg _) h.angle_error 2,
      mul_le_mul_of_nonneg_right h.small hl.le]
  have hh := axial (P:=U) (show 0 < ‖A‖ by linarith only [h.minA])
  have hx : 9/10 ≤ along A U := by
    nlinarith only [h.branch.2.2.1,h.size.1,hh.2.2,hj,h.small]
  have hd := lower_cost ht (by linarith only [he,h.upper]) (norm_nonneg _)
    (length_cap hs h.upper) h.paid.le (sq_nonneg ‖err A U‖) hx
    (by linarith only [he,h.radial,hh.2.2])
  rw [hh.2.1]
  linarith only [hd,hj]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
