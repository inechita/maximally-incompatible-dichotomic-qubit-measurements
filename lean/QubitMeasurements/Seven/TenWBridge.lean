import QubitMeasurements.Seven.TenWScaled

/-! Five-parameter sufficient sign test. All radial factors removed
from the discriminants are strictly positive. Non-strict overlap of
the stationary and capped prices at U q = y L² is retained. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
local notation "Vec₃" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3200000
noncomputable section

def capped (f : Frame) (y : ℝ) := 2*U f*f.q*y - y^2*L f^2

def RayTest (f : Frame) (y : ℝ) : Prop :=
  Accepted f y 0 1 ∨
  (0 ≤ U f ∧ U f*f.q ≤ y*L f^2 ∧ Accepted f y (U f^2) (2*L f^2)) ∨
  Accepted f y (capped f y) (2*f.q^2) ∨
  Accepted f y (y*Z f) (V f y)

theorem pull {f : Frame} {K y : ℝ} (hk : 0 < K) (g : Slice f y) (ht : RayTest f y) :
    PlanarTest (K*f.R) (K*f.a) (K*f.b) (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s) := by
  have hy := g.yp
  simp only [PlanarTest,factor_M,factor_N,factor_D,factor_U,factor_L,factor_Z,factor_V]
  rcases ht with h|⟨hu,hc,h⟩|h|h
  · left
    simpa only [mul_one,mul_zero] using scale_sign g hk zero_lt_one h
  · refine Or.inr (Or.inl ⟨mul_nonneg (by positivity) hu,?_,?_⟩)
    · linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ K^4*y^3 by positivity)]
    · convert scale_sign g hk (show 0 < K^4*y^4 by positivity) h using 1 <;> ring
  · refine Or.inr (Or.inr (Or.inl ?_))
    unfold capped at h
    convert scale_sign g hk (show 0 < K^2*y^2 by positivity) h using 1 <;> ring
  · refine Or.inr (Or.inr (Or.inr ?_))
    convert scale_sign g hk (show 0 < K^4*y^3 by positivity) h using 1
    ring

def Coverage : Prop :=
  ∀ x h τ σ y, Bounds x h τ σ y → Slice (frame x h τ σ) y → RayTest (frame x h τ σ) y

theorem transfer (hc : Coverage) {ρ a b p q r s : ℝ} (g : Region ρ a b p q r s) :
    PlanarTest ρ a b p q r s := by
  obtain ⟨K,x,h,τ,σ,y,hk,hb,hr,ha,hd,hp,hq,ht,hs⟩ := coordinates g
  have hg : Dilation (frame x h τ σ) K y := by
    unfold Dilation
    rw [hr,ha,hd,hp,hq,ht,hs]
    exact g
  have hy : 0 < y := by linarith only [hb.yl]
  have hh := slice hk hy hg
  have he := pull hk hh (hc x h τ σ y hb hh)
  rw [hr,ha,hd,hp,hq,ht,hs] at he
  exact he

theorem reduction (hc : Coverage) {d : Site} {x : Fin 7 → Vec₃}
    (hd : d = site1794 ∨ d = site2170) (h : Model d x) :
    normSum x < benchmark :=
  signed_reduction (fun _ _ _ _ _ _ _ g => transfer hc g) hd h

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
