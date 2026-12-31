import QubitMeasurements.Seven.OmitVariance

/-! A necessary error charge from the score. The nonpositive shift uses its own lower support. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

theorem scalar_charge {D m V B t s K : ℝ}
    (hd : 0 ≤ D) (hm : 0 ≤ m) (hv : 0 ≤ V) (hb : 0 ≤ B)
    (hl : 54/100 ≤ s) (hu : s ≤ 645/1000)
    (h : 3/4*(t+(2*D-m))+3/2*B ≤ 3*Real.sqrt 3/2*(t-V))
    (hp : 21/5*t-24/5*V-2*slope t*t*s ≤ 2*D-m+K) :
    84/100*D + 13/100*V + 284/100*B ≤ 1/2*m + K := by
  have hv' := mul_le_mul_of_nonneg_right root_bounds.1 hv
  unfold slope at hp
  split at hp
  next ht =>
    linarith only [hd,hm,hv,hb,h,hp,hv',
      mul_le_mul_of_nonneg_right sqrt_upper ht,mul_le_mul_of_nonneg_right hu ht]
  next ht =>
    have hn := le_of_not_ge ht
    linarith only [hd,hm,hv,hb,h,hp,hv',
      mul_le_mul_of_nonpos_right root_bounds.1 hn,mul_le_mul_of_nonpos_right hl hn]

theorem axial_cost {t a d J X : ℝ} (hl : -(4/100) ≤ t) (hu : t ≤ 28/1000)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hj : 0 ≤ J) (hx : 9/10 ≤ X)
    (he : X^2+J = 1-(t+1/9)+a^2-2*d) :
    2*fee t*a+2/5*a^2 ≤ 2*a*X+10/9*a*(2*d+J) := by
  obtain ⟨hc,hc'⟩ := fee_bound hl hu
  have hm : 2*(fee t + a/5-X) ≤ 10/9*(2*d+J) := by
    rcases le_total (fee t + a/5) X with h|h
    · linarith only [h,hd,hj]
    · have hh : 0 ≤ X+fee t+a/5-18/10 := by linarith only [hx,hc,ha]
      linarith only [mul_nonneg (sub_nonneg.mpr h) hh,he,hc',
        sq_nonneg (fee t-24/5*a)]
  linarith only [mul_le_mul_of_nonneg_left hm ha]

def charge (A U : V3) (d : ℝ) := 10/9*‖A‖*(2*d+‖err A U‖^2)

def totalCharge (x : Fin 7 → V3) :=
  charge (x 0) (P x) (-inner ℝ (x 1) (x 2)) +
  charge (x 1) (Q x) (-inner ℝ (x 2) (x 0)) +
  charge (x 2) (T x) (-inner ℝ (x 0) (x 1))

theorem Block.cost {A B C U V W : V3} {d e f R t : ℝ} (h : Block A B C U V W d e f R)
    (hl : -(4/100) ≤ t) (hu : t ≤ 28/1000) (ht : t = ‖A‖^2+‖B‖^2+‖C‖^2-1/9) :
    2*fee t*‖A‖+2/5*‖A‖^2 ≤ 2*inner ℝ A U + charge A U d := by
  have hh := axial (P:=U) (show 0 < ‖A‖ by linarith only [h.x])
  rw [hh.2.1,charge,← mul_assoc (2 : ℝ) ‖A‖ (along A U)]
  exact axial_cost hl hu (norm_nonneg _) h.first.paid.le (sq_nonneg _) h.high
    (by linarith only [ht,h.first.radial,hh.2.2])

end

end QubitSettings.Seven.Census.Thirteen.Omissions
