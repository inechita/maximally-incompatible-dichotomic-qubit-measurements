import QubitMeasurements.Seven.TenWideNegative

/-! A common linear lower bound for the three axial products. The
remaining score comparison can be evaluated without their product D.
Both prices are valid on their entire common domain: a negative endpoint
price is dominated by zero. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support
noncomputable section
set_option maxHeartbeats 3300000

def lower (f : Frame) (y : ℝ) := (15*A f y+10*B f y+10*C f y)/4
def d (f : Frame) := 20*f.R^2
def k (f : Frame) (y : ℝ) := 9*f.R^2+7*y*lower f y
def gain (f : Frame) (y : ℝ) :=
  365/100*k f y*M f y-(d f+k f y)*(M f y+y*N f y)
def surplus (f : Frame) (y W v : ℝ) :=
  k f y*(365/100*d f*J f*f.R^2*v -
    (d f+k f y)*(J f*(293/125*f.R^2-29/99*(f.a-f.b)^2)*v-3/2*f.b^2*W))
def bill (f : Frame) (y W v : ℝ) :=
  surplus f y W v * M f y + d f*y*lower f y*J f*v*gain f y

theorem lower_bound (f : Frame) (y : ℝ) :
    lower f y * D f y ≤ M f y^2 := by
  unfold lower D M
  linarith only [sq_nonneg (B f y*C f y - (A f y*B f y+A f y*C f y)/4),
    sq_nonneg (A f y*B f y-A f y*C f y)]

variable {f : Frame} {y W v : ℝ}

theorem positives (g : Slice f y) : 0 < d f ∧ 0 < k f y ∧ 0 < J f := by
  obtain ⟨ha,_,hc,_⟩ := g.positive
  have hA := g.first
  have hB := g.second
  have hr := g.rp
  have hy := g.yp
  unfold d k lower J
  exact ⟨by positivity,by positivity,by positivity⟩

theorem project (g : Slice f y) (hv : 0 < v) (hg : 0 ≤ gain f y)
    (hs : 0 ≤ bill f y W v) : 0 ≤ margin f y W v (k f y/d f) := by
  obtain ⟨hd,hk,hj⟩ := positives g
  obtain ⟨_,_,_,hD,hm,_⟩ := g.positive
  have he : d f^2*margin f y W v (k f y/d f) =
      surplus f y W v * D f y + d f*y*M f y*J f*v*gain f y := by
    unfold margin total head tail surplus gain
    field_simp
    ring
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hd)
  rw [he]
  apply nonneg_of_mul_nonneg_right _ hm
  have hp := mul_nonneg (mul_pos (mul_pos (mul_pos hd g.yp) hj) hv).le hg
  unfold bill at hs
  linarith only [mul_nonneg hs hD.le,mul_le_mul_of_nonneg_right (lower_bound f y) hp]

theorem end_or_zero (g : Slice f y) {j : ℝ} (hj : 0 < j)
    (hs : 0 ≤ margin f y (capped f y) (2*f.q^2) j) : RayTest f y := by
  have hv : 0 < 2*f.q^2 := mul_pos (by norm_num) (sq_pos_of_pos g.qp)
  rcases le_total 0 (capped f y) with he | he
  · exact Or.inr (Or.inr (Or.inl ⟨he,hv,margin_sound g he hv hj hs⟩))
  · have hp := mul_nonpos_of_nonpos_of_nonneg he
      (mul_nonneg (sq_nonneg f.b)
        (mul_pos (mul_pos (add_pos zero_lt_one hj) hj) g.positive.2.2.2.1).le)
    refine Or.inl ⟨le_rfl,zero_lt_one,margin_sound g le_rfl zero_lt_one hj ?_⟩
    apply nonneg_of_mul_nonneg_right _ hv
    unfold margin total head tail at hs ⊢
    linarith only [hp,hs]

def mixed (f : Frame) (y : ℝ) :=
  2*f.p*f.q*(2*f.q^2)*bill f y (y*Z f) (V f y) +
    (f.q+f.r)*f.s*V f y*bill f y (capped f y) (2*f.q^2)

theorem mixed_sound (g : Slice f y) (hr : f.R^2=f.a^2+f.b^2)
    (hg : 0 ≤ gain f y) (hs : 0 ≤ mixed f y) : RayTest f y := by
  obtain ⟨hd,hk,_⟩ := positives g
  have hj := div_pos hk hd
  have hv : 0 < V f y := mul_pos (add_pos
    (mul_pos (mul_pos (by norm_num) g.yp) g.L_pos)
    (mul_pos (mul_pos (by norm_num) g.rp) (add_pos g.pp g.sp))) g.L_pos
  have ht : 0 < 2*f.q^2 := mul_pos (by norm_num) (sq_pos_of_pos g.qp)
  have h₁ : 0 < 2*f.p*f.q*(2*f.q^2) :=
    mul_pos (mul_pos (mul_pos (by norm_num) g.pp) g.qp) ht
  have h₂ := mul_pos (mul_pos (add_pos g.qp g.rr) g.sp) hv
  unfold mixed at hs
  rcases overlap h₁.le h₂.le (add_pos h₁ h₂) hs with h|h
  · exact g.radial hr (margin_sound g (mul_pos g.yp (g.Z_pos hr)).le hv hj
      (project g hv hg h))
  · exact end_or_zero g hj (project g ht hg h)

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support
