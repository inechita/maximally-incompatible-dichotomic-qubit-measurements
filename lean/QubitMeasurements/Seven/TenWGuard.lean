import QubitMeasurements.Seven.TenWDomain

/-! An adverse control for dropping the strict right-hand singleton.
The remaining scalar tests allow this ray, but the weighted price
cannot certify it. This is not a claim of vector realizability. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
set_option maxHeartbeats 4000000

theorem cap_guard {k : ℝ} (hk : 0 < k) :
    ¬ Certificate (205*k) (133*k) (156*k) (23*k) (50*k) k (23*k) := by
  rintro ⟨w,j,hw,hj,h⟩
  have hw' : w ≤ 33*k^2 := by
    rcases hw with ⟨z,_,_,hz⟩ | hz
    · unfold base signed at hz
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
      linarith only [hz,mul_nonneg (sq_nonneg k) (sq_nonneg (z-2*k)),
        sq_nonneg (k*z),pow_pos hk 4]
    · unfold base offset at hz
      apply le_of_mul_le_mul_left _ (pow_pos hk 4)
      linarith only [hz,pow_pos hk 6]
  unfold sufficesAt budget denominator numerator triple tu uv tv at h
  have hv := mul_le_mul_of_nonneg_right hw'
    (show 0 ≤ (1+j)*j*k^8 by positivity)
  linarith only [h,hv,mul_nonneg (sq_nonneg (j-91/100)) (pow_pos hk 10).le,
    mul_pos hj (pow_pos hk 10),pow_pos hk 10]

theorem missing_cap :
    ∃ k : ℝ, 0 < k ∧
      2/5 < 205*k ∧
      (205*k)^2 = (133*k)^2+(156*k)^2 ∧
      5217/10000*(205*k) < 133*k ∧ 5217/10000*(205*k) < 156*k ∧
      0 < tu (133*k) (23*k) (50*k) k (23*k) ∧
      0 < uv (156*k) (23*k) (50*k) k (23*k) ∧
      (133*k)*k < (205*k-156*k)*(23*k+23*k) ∧
      ((133*k)*(50*k)+(156*k)*(23*k))*((133*k)*(50*k+k)+(156*k)*(23*k)) <
        (205*k)^2*(50*k)*(50*k+k) ∧
      (509/1000*(205*k))^2 < 1-(205*k)^2 ∧
      (1-(205*k)^2)*triple (133*k) (156*k) (23*k) (50*k) k (23*k) =
        denominator (133*k) (156*k) (23*k) (50*k) k (23*k)^2 ∧
      153*denominator (133*k) (156*k) (23*k) (50*k) k (23*k) <
        500*numerator (133*k) (156*k) (23*k) (50*k) k (23*k) ∧
      ¬ Certificate (205*k) (133*k) (156*k) (23*k) (50*k) k (23*k) := by
  let k := Real.sqrt (192484754280/18890933895305676)
  have hk : 0 < k := by unfold k; positivity
  have hs : k^2 = 192484754280/18890933895305676 :=
    Real.sq_sqrt (by norm_num)
  have hk₂ := sq_pos_of_pos hk
  have hk₄ := pow_pos hk 4
  refine ⟨k,hk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cap_guard hk⟩
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    linarith only [hs]
  · ring
  · linarith only [hk]
  · linarith only [hk]
  · unfold tu
    linarith only [hk₂]
  · unfold uv
    linarith only [hk₂]
  · linarith only [hk₂]
  · linarith only [hk₄]
  · linarith only [hs]
  · unfold triple denominator tu uv tv
    linarith only [congrArg (fun x : ℝ => x*k^6) hs]
  · unfold denominator numerator tu uv tv
    linarith only [hk₄]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
