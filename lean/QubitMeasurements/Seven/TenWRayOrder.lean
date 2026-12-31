import QubitMeasurements.Seven.TenWPanels

/-! Two monotone scalar functions on each feasible ray. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 3500000
noncomputable section

variable {f : Frame} {y x z l u : ℝ}

theorem mass_ray (f : Frame) (z : ℝ) :
    M f z = M f 0 + z*N f 0 + z^2*L f^2 := by
  unfold M N L base A B C
  ring

theorem numerator_ray (f : Frame) (z : ℝ) :
    N f z = N f 0 + 2*z*L f^2 := by
  unfold N L base A B C
  ring

theorem Slice.intercepts (g : Slice f y) : 0 < M f 0 ∧ 0 < N f 0 := by
  obtain ⟨ha,hb,_⟩ := g.positive
  have hp := g.pp
  have hq := g.qp
  have hr := g.rr
  have hs := g.sp
  have hA : 0 < A f 0 := by simpa [A] using mul_pos ha hq
  have hB : 0 < B f 0 := by simpa [B] using mul_pos hb hs
  have hC : 0 < C f 0 := by simpa [C] using add_pos (mul_pos ha hr) (mul_pos hb hp)
  exact ⟨by unfold M; positivity,by unfold N; positivity⟩

theorem Slice.mass_inc (g : Slice f y) (hx : 0 ≤ x) (hz : x ≤ z) :
    0 < M f x ∧ M f x ≤ M f z := by
  obtain ⟨hm,hn⟩ := g.intercepts
  rw [mass_ray f x,mass_ray f z]
  exact ⟨by positivity,add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hz hn.le))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hz 2) (sq_nonneg _))⟩

theorem Slice.share_inc (g : Slice f y) (hx : 0 ≤ x) (hz : x ≤ z) :
    x*N f x*M f z ≤ z*N f z*M f x := by
  have he : z*N f z*M f x - x*N f x*M f z =
      (z-x)*(M f 0*N f 0+2*(x+z)*L f^2*M f 0+x*z*L f^2*N f 0) := by
    rw [mass_ray f x,mass_ray f z,numerator_ray f x,numerator_ray f z]
    ring
  obtain ⟨hm,hn⟩ := g.intercepts
  have hp := hx.trans hz
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (sub_nonneg.mpr hz) (by positivity)

theorem Slice.axial_inc (g : Slice f y) (hx : 0 ≤ x) (hz : x ≤ z)
    (hA : 0 < A f x) (hB : 0 < B f x)
    (hA' : 0 < A f z) (hB' : 0 < B f z) :
    x*M f x^2 / D f x ≤ z*M f z^2 / D f z := by
  obtain ⟨ha,hb,_⟩ := g.positive
  have hp := g.pp
  have hq := g.qp
  have hr := g.rr
  have hs := g.sp
  have hz' := hx.trans hz
  have hc : 0 < C f x := by unfold C; positivity
  have hc' : 0 < C f z := by unfold C; positivity
  have factor (w : ℝ) (i : 0 < A f w) (j : 0 < B f w) (k : 0 < C f w) :
      w*M f w^2 / D f w = M f w * (w/A f w + w/B f w + w/C f w) := by
    unfold D M
    field_simp
    ring
  rw [factor x hA hB hc,factor z hA' hB' hc']
  obtain ⟨hm,hm'⟩ := g.mass_inc hx hz
  apply mul_le_mul hm' _ (by positivity) (hm.le.trans hm')
  refine add_le_add (add_le_add ((div_le_div_iff₀ hA hA').mpr ?_)
    ((div_le_div_iff₀ hB hB').mpr ?_)) ((div_le_div_iff₀ hc hc').mpr ?_)
  · unfold A
    linarith only [mul_le_mul_of_nonneg_left hz (mul_pos ha hq).le]
  · unfold B
    linarith only [mul_le_mul_of_nonneg_left hz (mul_pos hb hs).le]
  · unfold C
    linarith only [mul_le_mul_of_nonneg_left hz (add_pos (mul_pos ha hr) (mul_pos hb hp)).le]

def Exit (f : Frame) (l u : ℝ) : Prop :=
  A f l ≤ 0 ∨ B f l ≤ 0 ∨ 500*u*N f u ≤ 153*M f u ∨
  (0 < A f u ∧ 0 < B f u ∧ u*M f u^2 ≤ (509/1000*f.R)^2*D f u) ∨
  21*f.R^2*D f l ≤ 4*l*M f l^2

theorem Exit.sound (h : Exit f l u) (g : Slice f y) (hl : 0 ≤ l)
    (hy : l ≤ y) (hu : y ≤ u) : False := by
  obtain ⟨ha,hb,_,hd,hm,_⟩ := g.positive
  have ht : 0 < A f l := by
    have hh := g.first
    unfold A at hh ⊢
    apply lt_of_mul_lt_mul_left _ g.yp.le
    rcases lt_or_eq_of_le hy with he|he
    · linarith only [mul_nonneg hl hh.le,mul_pos (sub_pos.mpr he) (mul_pos ha g.qp)]
    · rw [he, mul_zero]; exact mul_pos g.yp hh
  have hv : 0 < B f l := by
    rcases lt_or_eq_of_le hy with he|he
    · exact g.before hl he
    · rw [he]; exact g.second
  rcases h with h|h|h|⟨i,j,k⟩|h
  · exact ht.not_ge h
  · exact hv.not_ge h
  · have hz := hm.trans_le (g.mass_inc g.yp.le hu).2
    linarith only [g.share_inc g.yp.le hu,mul_lt_mul_of_pos_right g.share hz,
      mul_le_mul_of_nonneg_right h hm.le]
  · have hz := g.axial_inc g.yp.le hu g.first g.second i j
    have hp := g.pp
    have hq := g.qp
    have hr := g.rr
    have hs := g.sp
    have hu' := g.yp.trans_le hu
    have hd' : 0 < D f u := mul_pos (mul_pos i j) (by unfold C; positivity)
    exact ((lt_div_iff₀ hd).mpr g.low).not_ge
      (hz.trans ((div_le_iff₀ hd').mpr k))
  · have hz := g.axial_inc hl hy ht hv g.first g.second
    have hp := g.pp
    have hq := g.qp
    have hr := g.rr
    have hs := g.sp
    have hd' : 0 < D f l := mul_pos (mul_pos ht hv) (by unfold C; positivity)
    have h₁ : 21/4*f.R^2 ≤ l*M f l^2 / D f l := (le_div_iff₀ hd').mpr
      (by linarith only [h])
    have h₂ : y*M f y^2 / D f y < 21/4*f.R^2 := (div_lt_iff₀ hd).mpr
      (by linarith only [g.high])
    exact h₂.not_ge (h₁.trans hz)

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
