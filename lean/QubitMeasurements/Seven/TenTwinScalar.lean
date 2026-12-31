import QubitMeasurements.Basic

/-! An angular variation bounds the axial length from below. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Twin

set_option maxHeartbeats 1500000

/-- Square the angular price bound. No division by a complementary side
length is necessary if that side has collapsed. -/
theorem angular_bound {t f a g b q : ℝ} (hf : 0 < f) (ht : 0 < 1-2*t^2)
    (hb : 0 ≤ b) (hg : g = f^2*(1-t^2)) (hs : g+b = 1-a^2)
    (hp : (1+2*t^2)*(g*b)/f ≤ q) (hq : q^2 = g*b*(1-a^2)) :
    (1-t^2)*(1+2*t^2)^2*(1-a^2-f^2*(1-t^2)) ≤ 1-a^2 := by
  have hg' : 0 < g := by
    rw [hg]
    exact mul_pos (sq_pos_of_pos hf) (by linarith only [ht])
  rw [show 1-a^2-f^2*(1-t^2) = b by linarith only [hs,hg]]
  rcases hb.eq_or_lt with h | h
  · rw [← h, mul_zero]
    linarith only [hs,h,hg']
  have h₁ : ((1+2*t^2)*(g*b))^2 ≤ (q*f)^2 :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hf).mp hp) 2
  rw [mul_pow q f, hq] at h₁
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hg' h) (sq_pos_of_pos hf))
  rw [hg] at h₁ ⊢
  linarith only [h₁]

theorem axial_lower {u a f : ℝ} (ha : 0 < a)
    (hu : 0 < u) (hd : 0 < 1-2*u) (he : f^2*(1-2*u)^2 = 4*a^2*u)
    (hi : (1-u)*(1+2*u)^2*(1-a^2-f^2*(1-u)) ≤ 1-a^2) :
    5/8 * (1-2*u) ≤ a := by
  let H := (3-4*u^2)*(1-2*u)^2
  let J := 7-4*u-4*u^2
  have hj : 0 < J := by
    unfold J
    linarith only [hd, mul_pos hd (by positivity : 0 < 1+2*u)]
  have h : H ≤ J*a^2 := by
    apply le_of_mul_le_mul_left _ hu
    have h₁ := mul_le_mul_of_nonneg_right hi (sq_nonneg (1-2*u))
    have h₂ := congrArg (fun z : ℝ => (1-u)^2*(1+2*u)^2*z) he
    change (1-u)^2*(1+2*u)^2*(f^2*(1-2*u)^2) = (1-u)^2*(1+2*u)^2*(4*a^2*u) at h₂
    unfold H J
    linarith only [h₁,h₂]
  have h₃ : 3*(1-2*u)^2 ≤ 7*a^2 := by
    apply le_of_mul_le_mul_left _ hj
    have h₄ : 0 ≤ 4*u*(3-4*u)*(1-2*u)^2 :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith only [hd])) (sq_nonneg _)
    unfold H J at h
    unfold J
    linarith only [h,h₄]
  exact le_of_sq_le_sq (by linarith only [h₃, sq_nonneg (1-2*u)]) ha.le

theorem strict_axial {t f a L : ℝ} (ha : 0 < a) (ht : 0 < t) (hd : 0 < 1-2*t^2)
    (he : f*(1-2*t^2) = 2*a*t)
    (hi : (1-t^2)*(1+2*t^2)^2*(1-a^2-f^2*(1-t^2)) ≤ 1-a^2)
    (hl : 9/5 ≤ L) : 1 < a*L + 4*t^3 := by
  have he' : f^2*(1-2*t^2)^2 = 4*a^2*t^2 := by rw [← mul_pow, he]; ring
  have hb := axial_lower ha (sq_pos_of_pos ht) hd he' hi
  have h₁ := mul_le_mul_of_nonneg_left hl ha.le
  have h₂ : 0 ≤ (4*t+3/4)*(t-3/8)^2 := by positivity
  linarith only [h₁,h₂,hb]

end QubitSettings.Seven.Census.Deletion.Ten.Twin
