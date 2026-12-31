import QubitMeasurements.Seven.TenWSlice

/-! A single discriminant per nonnegative price. The linear sign
after unsquaring follows uniformly from the exact axial slack. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 3200000
noncomputable section

def J (f : Frame) := f.R*(f.R+f.a)
def head (f : Frame) (y W v : ℝ) :=
  (J f*(293/125*f.R^2-29/99*(f.a-f.b)^2)*v-3/2*f.b^2*W)*D f y
def tail (f : Frame) (y v : ℝ) :=
  J f*(y*M f y*(M f y+y*N f y))*v
def total (f : Frame) (y v : ℝ) :=
  365/100*J f*(f.R^2*D f y+y*M f y^2)*v

def discriminant (f : Frame) (y W v : ℝ) :=
  (total f y v-head f y W v-tail f y v)^2-4*head f y W v*tail f y v

def Accepted (f : Frame) (y W v : ℝ) : Prop :=
  0 ≤ W ∧ 0 < v ∧ 0 ≤ discriminant f y W v

variable {f : Frame} {y K W v c : ℝ}

theorem Slice.linear (g : Slice f y) (hw : 0 ≤ W) (hv : 0 < v) :
    0 < total f y v-head f y W v-tail f y v := by
  obtain ⟨ha,_,_,hd,hm,_⟩ := g.positive
  have hj : 0 < J f := mul_pos g.rp (add_pos g.rp ha)
  have hh : head f y W v ≤ 293/125*J f*f.R^2*D f y*v := by
    unfold head
    linarith only [mul_nonneg (sq_nonneg (f.a-f.b)) (mul_pos (mul_pos hj hd) hv).le,
      mul_nonneg (sq_nonneg f.b) (mul_nonneg hw hd.le)]
  have ht : tail f y v < 3*J f*y*M f y^2*v := by
    unfold tail
    linarith only [mul_lt_mul_of_pos_left g.two (mul_pos (mul_pos (mul_pos hj g.yp) hm) hv)]
  unfold total
  linarith only [hh,ht,mul_pos (mul_pos (mul_pos hj (sq_pos_of_pos g.rp)) hd) hv,
    mul_pos (mul_pos (mul_pos hj g.yp) (sq_pos_of_pos hm)) hv]

theorem pass_mul {F T G : ℝ} (hc : 0 < c) (he : 0 < G-F-T)
    (hd : 0 ≤ (G-F-T)^2-4*F*T) : Pass (c*F) (c*T) (c*G) := by
  constructor
  · linarith only [mul_pos hc he]
  · linarith only [mul_nonneg (sq_nonneg c) hd]

theorem scale_sign (g : Slice f y) (hk : 0 < K) (hc : 0 < c)
    (h : Accepted f y W v) :
    Signs (K*f.R) (K*f.a) (K*f.b) (K^4*y^2*M f y) (K^4*y^3*N f y) (K^6*y^3*D f y)
      (K^2*c*W) (c*v) := by
  have hy := g.yp
  have hd := pass_mul (show 0 < K^10*y^3*c by positivity)
    (g.linear h.1 h.2.1) h.2.2
  unfold Signs
  convert hd using 1 <;> simp only [head,tail,total,J] <;> ring

/-- Nonnegative combinations of discriminants may certify an
overlap without selecting a unique winning price there. -/
theorem overlap {d e wt μ : ℝ} (hl : 0 ≤ wt) (hm : 0 ≤ μ) (hp : 0 < wt+μ)
    (h : 0 ≤ wt*d+μ*e) : 0 ≤ d ∨ 0 ≤ e := by
  by_contra! he
  rcases lt_or_eq_of_le hl with hh | hh
  · linarith only [h,mul_neg_of_pos_of_neg hh he.1,mul_nonpos_of_nonneg_of_nonpos hm he.2.le]
  · have ht : 0 < μ := by linarith only [hp,hh]
    linarith only [h,mul_neg_of_pos_of_neg ht he.2,mul_nonpos_of_nonneg_of_nonpos hl he.1.le]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
