import QubitMeasurements.Seven.TenWSupport

/-! Positivity of the support coefficient follows from the two-span
inequality. The choice of the smaller normalized span is fixed by tilt. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support
noncomputable section
set_option maxHeartbeats 3500000

def span (z w : ℝ) :=
  5/2*(272/1000*(z+3/4*z^2)+728/1000*(w+3/4*w^2))

theorem shape_sign {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    0 ≤ 77-503*(z+w)-1083*z*w + span z w*(371+231*(z+w)+91*z*w) := by
  have h₁ := mul_nonneg (show 0 ≤ span z w by unfold span; positivity)
    (show 0 ≤ 91*z*w by positivity)
  have h₂ := mul_nonneg (show 0 ≤ 5/2*(272/1000*(3/4*z^2)+728/1000*(3/4*w^2))
    by positivity) (show 0 ≤ 231*(z+w) by positivity)
  unfold span at h₁ ⊢
  linarith only [h₁,h₂,sq_nonneg (18*z-14*w-7),sq_nonneg (z-w),
    sq_nonneg (12*w-1),sq_nonneg z,sq_nonneg w,hz,hw,mul_pos hz hw]

theorem normalized_gain {z w h m n R : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hm : 0 < m) (hh : R^2*span z w ≤ h)
    (hs : n*((1+z)*(1+w)) ≤ m*(z*(1+w)+w*(1+z))) :
    0 ≤ 365/100*(9*R^2+7*h)*m-(20*R^2+(9*R^2+7*h))*(m+n) := by
  have hp := mul_nonneg (sq_nonneg R) (shape_sign hz hw)
  have hq := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ 371+231*(z+w)+91*z*w by positivity)
  have ht : 0 ≤ h := le_trans
    (mul_nonneg (sq_nonneg R) (by unfold span; positivity)) hh
  apply nonneg_of_mul_nonneg_right _
    (show 0 < (1+z)*(1+w) by positivity)
  linarith only [mul_nonneg hm.le hp,mul_le_mul_of_nonneg_left hq hm.le,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ 580*R^2+140*h by positivity)]

variable {f : Frame} {y z w : ℝ}

theorem lower_span (g : Slice f y) (hr : f.R^2=f.a^2+f.b^2)
    (_hz : 0 < z) (hw : 0 < w) (he : f.a*z=y*(f.q+f.r)) (hk : f.b*w=y*(f.p+f.s)) :
    f.R^2*span z w ≤ y*lower f y := by
  obtain ⟨ha,hb,_⟩ := g.positive
  have hy := g.yp
  have hp := g.pp
  have hq := g.qp
  have ht := g.rr
  have hs := g.sp
  have hl : f.a*(f.p+f.s) < f.b*(f.q+f.r) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hb hq).le
    linarith only [g.tilt,congrArg (fun r : ℝ => r*f.q*(f.q+f.r)) hr,
      mul_pos (mul_pos ha hb) (mul_pos hs ht),
      mul_pos (sq_pos_of_pos hb) (mul_pos hp hs)]
  have hwz : w ≤ z := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hb)
    linarith only [mul_lt_mul_of_pos_left hl hy,congrArg (fun r : ℝ => f.a*r) hk,
      congrArg (fun r : ℝ => f.b*r) he]
  have h₁ : 272/1000*f.R^2 ≤ f.a^2 := by
    have hR := g.rp
    linarith only [pow_le_pow_left₀ (by positivity) g.ap.le 2,sq_nonneg f.R]
  have h₂ : 0 ≤ (z+3/4*z^2)-(w+3/4*w^2) := by
    linarith only [hwz,pow_le_pow_left₀ hw.le hwz 2]
  have h₃ : f.R^2*span z w ≤ 5/2*(f.a^2*(z+3/4*z^2)+f.b^2*(w+3/4*w^2)) := by
    unfold span
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) h₂,
      congrArg (fun r : ℝ => r*(w+3/4*w^2)) hr]
  have h₄ : f.a^2*(z+3/4*z^2) = f.a*(y*(f.q+f.r))+3/4*(y*(f.q+f.r))^2 := by
    rw [← he]
    ring
  have h₅ : f.b^2*(w+3/4*w^2) = f.b*(y*(f.p+f.s))+3/4*(y*(f.p+f.s))^2 := by
    rw [← hk]
    ring
  rw [h₄,h₅] at h₃
  have hh := mul_pos hy g.first
  unfold lower A B C
  unfold A at hh
  linarith only [h₃,hh,sq_nonneg (y*(f.p-f.s)),sq_nonneg (y*(f.q-f.r))]

theorem share_span (g : Slice f y) (he : f.a*z=y*(f.q+f.r)) (hk : f.b*w=y*(f.p+f.s)) :
    y*N f y*((1+z)*(1+w)) ≤ M f y*(z*(1+w)+w*(1+z)) := by
  obtain ⟨ha,hb,_⟩ := g.positive
  have hy := g.yp
  have h := span_share ha hb (mul_pos hy g.pp) (mul_pos hy g.qp)
    (mul_pos hy g.rr) (mul_pos hy g.sp)
  have hA := factor_M f 1 y
  have hB := factor_N f 1 y
  simp only [one_mul,one_pow] at hA hB
  rw [hA,hB,← mul_add y f.q,← mul_add y f.p,← he,← hk] at h
  apply le_of_mul_le_mul_left _ (show 0 < y^2*f.a*f.b by positivity)
  linarith only [h]

theorem gain_nonneg (g : Slice f y) (hr : f.R^2=f.a^2+f.b^2) : 0 ≤ gain f y := by
  obtain ⟨ha,hb,_,_,hm,_⟩ := g.positive
  have hz := mul_pos g.yp (add_pos g.qp g.rr)
  have hw := mul_pos g.yp (add_pos g.pp g.sp)
  have he := mul_div_cancel₀ (y*(f.q+f.r)) ha.ne'
  have hk := mul_div_cancel₀ (y*(f.p+f.s)) hb.ne'
  have hs := lower_span g hr (div_pos hz ha) (div_pos hw hb) he hk
  have ht := normalized_gain (div_pos hz ha) (div_pos hw hb) hm hs (share_span g he hk)
  unfold gain k d
  linarith only [ht]

def Uniform : Prop :=
  ∀ x h τ σ y, View x h τ σ → Bounds x h τ σ y →
    let f := frame x h τ σ
    f.b*(f.q+f.r) < 50*(f.p+f.s)*f.a →
    Slice f y → start f < y → y < finish f h →
    conePoly f y < 0 → 0 ≤ mixed f y

theorem uniform_sound (hs : Uniform) : WideNegative := by
  intro x h τ σ y hv hb f hw g hl hu hc
  have hr := circle_frame x h τ σ
  exact mixed_sound g hr (gain_nonneg g hr) (hs x h τ σ y hv hb hw g hl hu hc)

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support
