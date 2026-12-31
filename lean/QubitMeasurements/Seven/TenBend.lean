import QubitMeasurements.Seven.TenFlowChart

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope

noncomputable section
set_option maxHeartbeats 3000000

/-- A separable curvature penalty on the normalized merged lengths. -/
def bend (t : ℝ) := (t-1/2)+(t-1/2)^2/4

theorem two_high {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : -1/4 ≤ w)
    (hp : 3*(u+v+w)+(u^2+v^2+w^2)+(u+v+w)^2+4*u*v*w=0) :
    4*(u+v+w)+(u^2+v^2+w^2) ≤ 0 := by
  have hm := mul_le_mul_of_nonneg_left hw (mul_nonneg hu hv)
  have hs : u+v ≤ -w := by
    linarith only [hp,hm,sq_nonneg (u-v),sq_nonneg w,sq_nonneg (u+v+w),sq_nonneg u,sq_nonneg v]
  have ha := pow_le_pow_left₀ (add_nonneg hu hv) hs 2
  linarith only [hp,hm,ha,sq_nonneg (u-v),sq_nonneg (u+v+w),sq_nonneg u,sq_nonneg v]

theorem one_high {u v w : ℝ} (hu : 0 ≤ u) (hv : -1/4 ≤ v) (hw : -1/4 ≤ w)
    (hp : 3*(u+v+w)+(u^2+v^2+w^2)+(u+v+w)^2+4*u*v*w=0) :
    4*(u+v+w)+(u^2+v^2+w^2) ≤ 0 := by
  rcases le_total 0 v with h|h
  · exact two_high hu h hw hp
  rcases le_total 0 w with i|i
  · linarith only [two_high hu i hv (by linarith only [hp])]
  linarith only [hp,mul_nonneg hu (mul_nonneg_of_nonpos_of_nonpos h i),sq_nonneg (u+v+w),
    sq_nonneg u,sq_nonneg v,sq_nonneg w]

theorem bend_sum {r s t : ℝ} (hr : 1/4 ≤ r) (hs : 1/4 ≤ s) (ht : 1/4 ≤ t)
    (hp : r^2+s^2+t^2+2*r*s*t=1) : bend r + bend s + bend t ≤ 0 := by
  unfold bend
  rcases le_total (1/2) r with h|h
  · linarith only [one_high (sub_nonneg.mpr h) (show -1/4 ≤ s-1/2 by linarith)
      (show -1/4 ≤ t-1/2 by linarith) (by linarith only [hp])]
  rcases le_total (1/2) s with i|i
  · linarith only [one_high (sub_nonneg.mpr i) (show -1/4 ≤ r-1/2 by linarith)
      (show -1/4 ≤ t-1/2 by linarith) (by linarith only [hp])]
  rcases le_total (1/2) t with j|j
  · linarith only [one_high (sub_nonneg.mpr j) (show -1/4 ≤ r-1/2 by linarith)
      (show -1/4 ≤ s-1/2 by linarith) (by linarith only [hp])]
  nlinarith only [hr,hs,ht,h,i,j]

theorem adjusted_poly {t : ℝ} (h : 1/2 ≤ t) (ht : t ≤ 4/5) :
    t^4 ≤ ((519/1000 + 5/4*bend t)^2 - t^2)*(4-3*t^2) := by
  have hi : t-1/2 ≤ 3/10 := by linarith
  have ha (k : ℕ) := mul_le_mul_of_nonneg_right hi (pow_nonneg (sub_nonneg.mpr h) k)
  unfold bend
  linarith only [h,ha 1,ha 2,ha 3,ha 4,ha 5]

theorem adjusted_bound {K t C b : ℝ} (hk : 22/25 < K) (hb : 5/4 ≤ b)
    (ht : 1/2 ≤ t) (hc : C < 4/5)
    (hp : (C^2-(K*t)^2)*(4*K^2-3*(K*t)^2) < (K*t)^4) :
    C ≤ K*(519/1000 + b*bend t) := by
  have hK : 0 < K := by linarith
  have hz : 0 ≤ bend t := by unfold bend; linarith [sq_nonneg (t-1/2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hb hz)) hK.le)
  rcases le_total (4/5) t with hi|hi
  · have he : 9/10+1/100 ≤ 519/1000+5/4*bend t := by unfold bend; nlinarith
    linarith only [hc,mul_le_mul hk.le he (by norm_num) hK.le]
  have hs : 0 < 4*K^2-3*(K*t)^2 := by
    have hu : 0 < 4-3*t^2 := by nlinarith
    linarith only [mul_pos (sq_pos_of_pos hK) hu]
  apply le_of_sq_le_sq _ (mul_nonneg hK.le (by linarith))
  apply le_of_mul_le_mul_right _ hs
  linarith only [hp,mul_le_mul_of_nonneg_left (adjusted_poly ht hi) (pow_nonneg hK.le 4)]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope
