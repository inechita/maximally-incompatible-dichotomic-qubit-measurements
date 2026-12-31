import QubitMeasurements.Seven.TenWPlane

/-! Explicit common residual for both placements. The radial relation
and the power relation remove two degrees of freedom. Each point
retains all strict sign tests, including the unused right singleton. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2800000
noncomputable section

structure Region (ρ a b p q r s : ℝ) : Prop where
  radius : 2/5 < ρ
  radial : ρ^2 = a^2+b^2
  ap : 5217/10000*ρ < a
  bp : 5217/10000*ρ < b
  pp : 0 < p
  qp : 0 < q
  rp : 0 < r
  sp : 0 < s
  xy : 0 < tu a p q r s
  yz : 0 < uv b p q r s
  cap : (ρ-b)*(p+s) < a*r
  tilt : (a*q+b*s)*(a*(q+r)+b*p) < ρ^2*q*(q+r)
  low : (509/1000*ρ)^2 < 1-ρ^2
  unit : (1-ρ^2)*triple a b p q r s = denominator a b p q r s^2
  share : 153*denominator a b p q r s < 500*numerator a b p q r s

variable {x : Fin 7 → V} {d : Site}

theorem region (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hl : benchmark ≤ normSum x) :
    Region ‖centre x‖ ‖Y x‖ ‖C x‖ (p x) (q x) (r x) (s x) := by
  have hs := sector hd h hl
  have sh := shape hs (coupled hd h hs.disk)
  obtain ⟨_,_,_,ha⟩ := hs.large
  have he : 1-‖centre x‖^2 = ‖axis x‖^2 := by linarith only [angular_unit hd h]
  refine ⟨radius_lower hd h hl,hs.disk.rad,ha,hs.transverse,sh.pp,sh.qp,sh.rp,sh.sp,
    ?_,?_,right_cap hd h hs,tilt_cut hd h hs,?_,?_,?_⟩
  · rw [sh.products.1]
    exact mul_pos sh.tp sh.up
  · rw [sh.products.2.1]
    exact mul_pos sh.up sh.vp
  · rw [he]
    exact pow_lt_pow_left₀ (axis_lower hd h hl) (by positivity) (by decide)
  · rw [he]
    exact sh.power.2
  · exact lt_of_not_ge fun hb => hl.not_gt (planar_cut hd h hb)

theorem planar_reduction
    (hc : ∀ ρ a b p q r s, Region ρ a b p q r s → Certificate ρ a b p q r s)
    (hd : d = site1794 ∨ d = site2170) (h : Model d x) :
    normSum x < benchmark := by
  by_contra! hl
  exact hl.not_gt (safe hd h (hc _ _ _ _ _ _ _ (region hd h hl)))

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
