import QubitMeasurements.Seven.TenWCone
import QubitMeasurements.Seven.TenWRayOrder

/-! A degree-six panel suffices even though the apparent degree is
eight. The leading term cancels identically on every ray. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 2400000
noncomputable section

theorem band_conePoly (f : Frame) : Band (conePoly f) 6 := by
  have h : Band (fun y => 2*M f y-y*N f y) 1 := by
    have he : (fun y => 2*M f y-y*N f y) = (fun y => 2*M f 0 + y*N f 0) := by
      funext y
      rw [mass_ray f y,numerator_ray f y]
      ring
    rw [he]
    exact affine_band _ _
  have hg := ((coeff 225).times ((band_M f).raise 2)).times (h.raise 2)
  have hk := (((coeff (56*f.R^2)).times (band_D f)).times (band_N f)).times
    (((coeff 30).times (band_M f)).minus (scale_var.times (band_N f)))
  exact hg.minus hk

theorem cone_panel {l u y : ℝ} {f : Frame} (g : Slice f y)
    (hp : Panel 6 l u (conePoly f)) (hl : l ≤ y) (hu : y ≤ u) :
    RayTest f y :=
  cone_sound g (hp.nonneg (band_conePoly f) hl hu)

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
