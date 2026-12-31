import QubitMeasurements.Seven.TenWSlopes

/-! A price-free bound valid at every angular frame. The only test is
one polynomial inequality in the four shape coordinates and the scale.
No division near a vanishing axial component is needed. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 3300000
noncomputable section

def coneWeight (z : ℝ) := 39/100 + 194/100*z

def coneGain (z : ℝ) :=
  365/100*coneWeight z*(14+15*z)-(1+coneWeight z)*(14+45*z)

def conePoly (f : Frame) (y : ℝ) :=
  225*M f y^2*(2*M f y-y*N f y)^2 -
    56*f.R^2*D f y*N f y*(30*M f y-y*N f y)

theorem cone_gain {z : ℝ} (hz : 0 ≤ z) : 0 ≤ coneGain z := by
  unfold coneGain coneWeight
  linarith only [hz,sq_nonneg z]

theorem cone_base {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ coneWeight z*(14+15*z)*(365/100-(1+coneWeight z)*(293/125)) +
      4*z*(1+z)*coneGain z := by
  unfold coneGain coneWeight
  linarith only [sq_nonneg ((z-1/4)^2),mul_nonneg hz (sq_nonneg (z-1/4)),
    sq_nonneg (z-1/4),sq_nonneg (z-1/4+1/10)]

theorem cone_parameters {m n d y : ℝ} (hy : 0 < y) (hn : 0 < n)
    (ht : y*n < 2*m) (hc : 56*d*n*(30*m-y*n) ≤ 225*m^2*(2*m-y*n)^2) :
    ∃ z : ℝ, 0 < z ∧ (m+y*n)*(14+15*z)=m*(14+45*z) ∧
      4*z*(1+z)*d ≤ y*m^2 := by
  let v := 15*(2*m-y*n)
  let z := 14*y*n/v
  have hv : 0 < v := mul_pos (by norm_num) (sub_pos.mpr ht)
  have he : z*v = 14*y*n := div_mul_cancel₀ _ hv.ne'
  have hk : (1+z)*v = 30*m-y*n := by
    rw [add_mul,one_mul,he]
    unfold v
    ring
  refine ⟨z,by unfold z; positivity,?_,?_⟩
  · unfold v at he
    linarith only [he]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
    rw [show 4*z*(1+z)*d*v^2 = 4*(z*v)*((1+z)*v)*d by ring,he,hk]
    unfold v
    linarith only [mul_le_mul_of_nonneg_left hc hy.le]

theorem cone_scalar {z d l t : ℝ} (hz : 0 < z) (hd : 0 < d)
    (ht : t*(14+15*z)=l*(14+45*z)) (hl : 4*z*(1+z)*d ≤ l) :
    (1+coneWeight z)*(coneWeight z*(293/125*d)+t) ≤
      coneWeight z*(365/100*(d+l)) := by
  have h := mul_nonneg (cone_base hz.le) hd.le
  have k := mul_le_mul_of_nonneg_right hl (cone_gain hz.le)
  unfold coneGain at h k
  apply le_of_mul_le_mul_right _ (show 0 < 14+15*z by positivity)
  linarith only [h,k,congrArg (fun r : ℝ => (1+coneWeight z)*r) ht]

theorem cone_sound {f : Frame} {y : ℝ} (g : Slice f y)
    (hp : 0 ≤ conePoly f y) : RayTest f y := by
  obtain ⟨ha,_,_,hd,hm,hn⟩ := g.positive
  have hj : 0 < J f := mul_pos g.rp (add_pos g.rp ha)
  have he : 56*(f.R^2*D f y)*N f y*(30*M f y-y*N f y) ≤
      225*M f y^2*(2*M f y-y*N f y)^2 := by
    unfold conePoly at hp
    linarith only [hp]
  obtain ⟨z,hz,ht,hl⟩ := cone_parameters g.yp hn g.two he
  have hk : y*M f y*(M f y+y*N f y)*(14+15*z)=y*M f y^2*(14+45*z) := by
    rw [mul_assoc (y*M f y),ht]
    ring
  have hs := cone_scalar hz (mul_pos (sq_pos_of_pos g.rp) hd) hk hl
  have hw : 0 < coneWeight z := by unfold coneWeight; positivity
  refine Or.inl ⟨le_rfl,zero_lt_one,margin_sound g le_rfl zero_lt_one hw ?_⟩
  unfold margin total head tail
  have hx := mul_nonneg (sq_nonneg (f.a-f.b))
    (mul_pos (mul_pos hj hd) (mul_pos (add_pos zero_lt_one hw) hw)).le
  linarith only [mul_le_mul_of_nonneg_left hs hj.le,hx]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
