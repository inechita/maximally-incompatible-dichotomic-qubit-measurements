import QubitMeasurements.Seven.TenWSupportGain

/-! Three fixed scale intervals, clipped to the final admissible scale.
The remaining checks depend only on the four angular parameters.
Each panel is an ordinary degree-nine polynomial coefficient check. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support
noncomputable section
set_option maxHeartbeats 3500000

variable (f : Frame)

theorem band_lower : Band (lower f) 1 := by
  have h := (((coeff 15).times (band_A f)).plus ((coeff 10).times (band_B f))).plus
    ((coeff 10).times (band_C f))
  unfold lower
  simp only [div_eq_mul_inv]
  exact h.times (coeff ((4:ℝ)⁻¹))

theorem band_k : Band (k f) 2 :=
  (coeff (9*f.R^2)).plus (((coeff 7).times scale_var).times (band_lower f))

theorem band_gain : Band (gain f) 4 :=
  (((coeff (365/100)).times (band_k f)).times (band_M f)).minus
    (((coeff (d f)).plus (band_k f)).times ((band_M f).plus (scale_var.times (band_N f))))

theorem band_bill {g h : ℝ → ℝ} {n : ℕ} (hg : Band g n) (hh : Band h n) :
    Band (fun y => bill f y (g y) (h y)) (6+n) := by
  have hs : Band (fun y => surplus f y (g y) (h y)) (4+n) := by
    have hu := ((coeff (J f*(293/125*f.R^2-29/99*(f.a-f.b)^2))).times hh).minus
      ((coeff (3/2*f.b^2)).times hg)
    have hx := (band_k f).times (((coeff (365/100*d f*J f*f.R^2)).times hh).minus
      (((coeff (d f)).plus (band_k f)).times hu))
    exact hx.widen (by omega)
  have hy := (((((coeff (d f)).times scale_var).times (band_lower f)).times (coeff (J f))).times
    hh).times (band_gain f)
  exact ((hs.times (band_M f)).plus hy).widen (by omega)

theorem band_mixed : Band (mixed f) 9 := by
  have hv : Band (V f) 1 :=
    ((((coeff 4).times scale_var).times (coeff (L f))).plus
      (coeff (2*f.R*(f.p+f.s)))).times (coeff (L f))
  have hc : Band (capped f) 2 :=
    ((coeff (2*U f*f.q)).times scale_var).minus
      ((scale_var.raise 2).times (coeff (L f^2)))
  have h₁ := band_bill f (scale_var.times (coeff (Z f))) hv
  have h₂ := band_bill f hc ((coeff (2*f.q^2)).widen (by decide : 0 ≤ 2))
  exact ((coeff (2*f.p*f.q*(2*f.q^2))).times h₁).plus
    (((coeff ((f.q+f.r)*f.s)).times hv).times h₂)

def Bands (u : ℝ) : Prop :=
  Panel 9 0 (min (1/4) u) (mixed f) ∧
  (1/4 < u → Panel 9 (1/4) (min (3/8) u) (mixed f)) ∧
  (3/8 < u → Panel 9 (3/8) u (mixed f))

theorem Bands.sound {f : Frame} {u y : ℝ} (h : Bands f u)
    (hy : 0 ≤ y) (hu : y < u) : 0 ≤ mixed f y := by
  rcases le_or_gt y (1/4) with hl|hl
  · exact h.1.nonneg (band_mixed f) hy (le_min hl hu.le)
  rcases le_or_gt y (3/8) with hh|hh
  · exact (h.2.1 (hl.trans hu)).nonneg (band_mixed f) hl.le (le_min hh hu.le)
  exact (h.2.2 (hh.trans hu)).nonneg (band_mixed f) hh.le hu.le

def Angular : Prop :=
  ∀ x h τ σ, View x h τ σ →
    let f := frame x h τ σ
    f.b*(f.q+f.r) < 50*(f.p+f.s)*f.a →
    0 < B f (start f) → start f < finish f h →
    Bands f (finish f h)

theorem angular_uniform (hp : Angular) : Uniform := by
  intro x h τ σ y hv _ f hw g hl hu _
  have hh := g.before (le_trans (by norm_num : (0:ℝ) ≤ 1/18) (le_max_left _ _)) hl
  exact (hp x h τ σ hv hw hh (hl.trans hu)).sound g.yp.le hu

theorem angular_sound (hp : Angular) : WideNegative :=
  uniform_sound (angular_uniform hp)

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support
