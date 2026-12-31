import QubitMeasurements.Seven.TenWRay

/-! The unit equation cancels K from the two axial bounds.
No extra orientation or stationarity assumption is imposed. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 3000000
noncomputable section

structure Slice (f : Frame) (y : ℝ) : Prop where
  rp : 0 < f.R
  ap : 5217/10000*f.R < f.a
  bp : 5217/10000*f.R < f.b
  pp : 0 < f.p
  qp : 0 < f.q
  rr : 0 < f.r
  sp : 0 < f.s
  yp : 0 < y
  first : 0 < A f y
  second : 0 < B f y
  tilt : (f.a*f.q+f.b*f.s)*(f.a*(f.q+f.r)+f.b*f.p) < f.R^2*f.q*(f.q+f.r)
  share : 153*M f y < 500*y*N f y
  low : (509/1000*f.R)^2*D f y < y*M f y^2
  high : 4*y*M f y^2 < 21*f.R^2*D f y

variable {K y : ℝ} {f : Frame}

theorem power_identity (hk : 0 < K) (hy : 0 < y) (g : Dilation f K y) :
    (1-(K*f.R)^2)*D f y = K^2*y*M f y^2 := by
  have hu := Region.unit g
  rw [factor_D,factor_M] at hu
  apply mul_left_cancel₀ (show K^6*y^3 ≠ 0 by positivity)
  linarith only [hu]

theorem slice (hk : 0 < K) (hy : 0 < y) (g : Dilation f K y) : Slice f y := by
  unfold Dilation at g
  have he := power_identity hk hy g
  have hd := g.triple_pos.1
  rw [factor_D] at hd
  have hd' : 0 < D f y := pos_of_mul_pos_right hd (by positivity)
  have ht : 0 < K*y := mul_pos hk hy
  have ha := g.xy
  have hb := g.yz
  rw [factor_A] at ha
  rw [factor_B] at hb
  have hs := g.share
  rw [factor_M,factor_N] at hs
  refine ⟨?_,?_,?_,pos_of_mul_pos_right g.pp ht.le,pos_of_mul_pos_right g.qp ht.le,
    pos_of_mul_pos_right g.rp ht.le,pos_of_mul_pos_right g.sp ht.le,hy,
    pos_of_mul_pos_right ha (by positivity),pos_of_mul_pos_right hb (by positivity),
    ?_,?_,?_,?_⟩
  · exact pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 2/5).trans g.radius) hk.le
  · apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [g.ap]
  · apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [g.bp]
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ K^4*y^2 by positivity)
    linarith only [g.tilt]
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ K^4*y^2 by positivity)
    linarith only [hs]
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg K)
    linarith only [he,mul_lt_mul_of_pos_right g.low hd']
  · have hu := pow_lt_pow_left₀ g.radius (by norm_num) (by decide : (2 : ℕ) ≠ 0)
    apply lt_of_mul_lt_mul_left _ (sq_nonneg K)
    linarith only [he,mul_lt_mul_of_pos_right hu hd']

theorem Slice.positive (g : Slice f y) :
    0 < f.a ∧ 0 < f.b ∧ 0 < C f y ∧ 0 < D f y ∧ 0 < M f y ∧ 0 < N f y := by
  have ha : 0 < f.a := by linarith only [g.ap,g.rp]
  have hb : 0 < f.b := by linarith only [g.bp,g.rp]
  have hp := g.pp
  have hq := g.qp
  have hr := g.rr
  have hs := g.sp
  have hy := g.yp
  have hx := g.first
  have hz := g.second
  have hc : 0 < C f y := by unfold C; positivity
  exact ⟨ha,hb,hc,by unfold D; positivity,by unfold M; positivity,by unfold N; positivity⟩

/-- Three exact slack terms bound the axial cost. -/
theorem Slice.two (g : Slice f y) : y*N f y < 2*M f y := by
  obtain ⟨ha,hb,hc,_⟩ := g.positive
  have h₁ : y*((f.q+f.r)^2+f.p^2) < A f y + C f y := by
    unfold A C
    linarith only [mul_pos ha (add_pos g.qp g.rr),mul_pos hb g.pp]
  have h₂ : y*(f.q^2+f.s^2) < A f y + B f y := by
    unfold A B
    linarith only [mul_pos ha g.qp,mul_pos hb g.sp]
  have h₃ : y*(f.r^2+(f.p+f.s)^2) < B f y + C f y := by
    unfold B C
    linarith only [mul_pos ha g.rr,mul_pos hb (add_pos g.pp g.sp)]
  unfold N M
  linarith only [mul_lt_mul_of_pos_right h₁ g.second,
    mul_lt_mul_of_pos_right h₂ hc,mul_lt_mul_of_pos_right h₃ g.first]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
