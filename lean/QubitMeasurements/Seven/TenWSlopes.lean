import QubitMeasurements.Seven.TenWPanels

/-! A fixed Cauchy weight gives a degree-six radial test, or a
degree-five stationary or capped test. Different polynomials may
be combined before certification. Both closed endpoints are retained. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 3000000
noncomputable section

def margin (f : Frame) (y W v j : ℝ) :=
  j * total f y v - (1+j) * (j * head f y W v + tail f y v)

theorem margin_sound {f : Frame} {y W v j : ℝ} (g : Slice f y)
    (_hw : 0 ≤ W) (hv : 0 < v) (hj : 0 < j) (he : 0 ≤ margin f y W v j) :
    0 ≤ discriminant f y W v := by
  unfold margin at he
  have hh : j^2 * head f y W v + tail f y v ≤
      j*(total f y v-head f y W v-tail f y v) := by linarith only [he]
  obtain ⟨ha,_,_,_,hm,hn⟩ := g.positive
  have ht : 0 < tail f y v := mul_pos (mul_pos (mul_pos g.rp (add_pos g.rp ha))
    (mul_pos (mul_pos g.yp hm) (add_pos hm (mul_pos g.yp hn)))) hv
  unfold discriminant
  rcases le_total (head f y W v) 0 with hn' | hp
  · linarith only [sq_nonneg (total f y v-head f y W v-tail f y v),
      mul_nonpos_of_nonpos_of_nonneg hn' ht.le]
  have he' := pow_le_pow_left₀ (add_nonneg (mul_nonneg (sq_nonneg j) hp) ht.le) hh 2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hj)
  linarith only [he',sq_nonneg (j^2*head f y W v-tail f y v)]

variable {g k : ℝ → ℝ} {n : ℕ}

theorem band_margin (f : Frame) (j : ℝ) (hw : Band g (2+n)) (hv : Band k n) :
    Band (fun y => margin f y (g y) (k y) j) (5+n) := by
  have hx : Band (fun y => head f y (g y) (k y)) (5+n) := by
    have h := (((coeff (J f*(293/125*f.R^2-29/99*(f.a-f.b)^2))).times hv).minus
      ((coeff (3/2*f.b^2)).times hw)).times (band_D f)
    exact h.widen (by omega)
  have hy : Band (fun y => tail f y (k y)) (5+n) :=
    ((coeff (J f)).times ((scale_var.times (band_M f)).times
      ((band_M f).plus (scale_var.times (band_N f))))).times hv
  have hz : Band (fun y => total f y (k y)) (5+n) :=
    ((coeff (365/100*J f)).times (((coeff (f.R^2)).times (band_D f)).plus
      (scale_var.times ((band_M f).raise 2)))).times hv
  have hh := ((coeff j).times hz).minus
    ((coeff (1+j)).times (((coeff j).times hx).plus hy))
  exact hh.widen (by omega)

def slopeRadial (f : Frame) (j y : ℝ) := margin f y (y*Z f) (V f y) j
def slopeStationary (f : Frame) (j y : ℝ) := margin f y (U f^2) (2*L f^2) j
def slopeEnd (f : Frame) (j y : ℝ) := margin f y (capped f y) (2*f.q^2) j

theorem band_slopeRadial (f : Frame) (j : ℝ) : Band (slopeRadial f j) 6 := by
  have h : Band (V f) 1 :=
    ((((coeff 4).times scale_var).times (coeff (L f))).plus
      (coeff (2*f.R*(f.p+f.s)))).times (coeff (L f))
  exact band_margin f j ((scale_var.times (coeff (Z f))).widen
    (by decide : 1+0 ≤ 2+1)) h

theorem band_slopeStationary (f : Frame) (j : ℝ) : Band (slopeStationary f j) 5 :=
  band_margin f j ((coeff (U f^2)).widen (by decide : 0 ≤ 2+0)) (coeff (2*L f^2))

theorem band_slopeEnd (f : Frame) (j : ℝ) : Band (slopeEnd f j) 5 := by
  have h : Band (capped f) (2+0) :=
    ((coeff (2*U f*f.q)).times scale_var).minus
      ((scale_var.raise 2).times (coeff (L f^2)))
  exact band_margin f j h (coeff (2*f.q^2))

def MixSix (l u : ℝ) (g k : ℝ → ℝ) : Prop :=
  ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α+β ∧
    Panel 6 l u (fun z => α*g z + β*k z)

def Slopes (f : Frame) (l u : ℝ) : Prop :=
  ∃ j b, 0 < j ∧ 0 < b ∧
    (Panel 6 l u (slopeRadial f j) ∨
    (0 ≤ U f ∧ U f*f.q ≤ l*L f^2 ∧ MixSix l u (slopeRadial f j) (slopeStationary f b)) ∨
    (u*L f^2 ≤ U f*f.q ∧ MixSix l u (slopeRadial f j) (slopeEnd f b)))

theorem Slopes.sound {f : Frame} {l u y : ℝ} (hc : Slopes f l u)
    (hr : f.R^2 = f.a^2+f.b^2) (hs : Slice f y)
    (hl : l ≤ y) (hu : y ≤ u) : RayTest f y := by
  obtain ⟨j,b,hj,hb,h⟩ := hc
  have hx := band_slopeRadial f j
  have hv : 0 < V f y := mul_pos (add_pos
    (mul_pos (mul_pos (by norm_num) hs.yp) hs.L_pos)
    (mul_pos (mul_pos (by norm_num) hs.rp) (add_pos hs.pp hs.sp))) hs.L_pos
  have hray (hp : 0 ≤ slopeRadial f j y) : RayTest f y :=
    hs.radial hr (margin_sound hs (mul_pos hs.yp (hs.Z_pos hr)).le hv hj hp)
  rcases h with h | ⟨ht,he,α,β,ha,hb',hp,t⟩ | ⟨he,α,β,ha,hb',hp,t⟩
  · exact hray (h.nonneg hx hl hu)
  · have hz : Band (slopeStationary f b) 6 := (band_slopeStationary f b).widen (by decide)
    rcases Panel.either t hx hz ha hb' hp hl hu with h'|hi
    · exact hray h'
    · exact hs.stationary ht (he.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _)))
        (margin_sound hs (sq_nonneg (U f)) (mul_pos (by norm_num) (sq_pos_of_pos hs.L_pos)) hb hi)
  · have hz : Band (slopeEnd f b) 6 := (band_slopeEnd f b).widen (by decide)
    rcases Panel.either t hx hz ha hb' hp hl hu with h'|hi
    · exact hray h'
    · have hh := (mul_le_mul_of_nonneg_right hu (sq_nonneg (L f))).trans he
      have hw : 0 ≤ capped f y := by
        unfold capped
        linarith only [mul_le_mul_of_nonneg_left hh hs.yp.le,sq_nonneg (y*L f)]
      exact hs.endpoint hh (margin_sound hs hw
        (mul_pos (by norm_num) (sq_pos_of_pos hs.qp)) hb hi)

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
