import QubitMeasurements.Seven.TenJCube

/-! A fixed axial tangent and a radius chord leave only affine occurrences
of z in the unsquared test. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
noncomputable section
open Compression
set_option maxHeartbeats 4700000
variable {a K z k r v w L X : ℝ}

def upper (a z : ℝ) := 2+2*a^2-(2-1307/1000*a^2)*z

theorem replace_radius (hc : Cube a K z k r v w)
    (h : X^2 ≤ 4*a^2+2*K*(K-z)+(6/25)*a^2*(z/K)) : X^2 ≤ upper a z := by
  have hp : 0 < a := by linarith only [hc.domain.axis]
  have hk : 0 < K := by linarith only [hc.domain.radius]
  have hz : 0 < z := by linarith only [hc.domain.floorZ]
  have hlo : 916/1000 ≤ K := by
    have hu := pow_le_pow_left₀ hp.le hc.domain.high.le 2
    nlinarith only [hu,hk,hc.domain.circle]
  have hh : K ≤ 1 := by nlinarith only [hc.domain.circle,sq_nonneg a]
  have h1 : 2*(1-K) ≤ 1044/1000*a^2 := by
    linarith only [hc.domain.circle,mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hh),
      sq_nonneg a]
  have h2 : 6/25*(z/K) ≤ 263/1000*z := by
    rw [← mul_div_assoc,div_le_iff₀ hk]
    linarith only [mul_le_mul_of_nonneg_left hlo hz.le,hz]
  unfold upper
  linarith only [h,hc.domain.circle,mul_le_mul_of_nonneg_right h1 hz.le,
    mul_le_mul_of_nonneg_left h2 (sq_nonneg a)]

def Affine (a z k r v w : ℝ) : Prop :=
  let s := 2*v*k^2
  let j := coeff r v s
  let V := upper a z
  let m := (V+36/25-24/5*a)*(2-w)
  let H := (12/5)*((47767/25000-a-(r+v)*k)^2-V+4*a^2)*(1-z^2) +
      m*a*((1-z^2)-j*(1-s))
  0 ≤ H ∧ (m*j)^2*(1-a^2-z^2)*disc k r v w ≤ radial k r v*H^2

theorem affine_strict (e : Flow L) (h : Window e.toFrame)
    (hr : e.marked.α = r*k) (hv : e.marked.β = v*k)
    (hs : e.marked.β*e.ξ = 2*v*k^2) (hc : Cube e.a e.K e.z k r v w)
    (hm : (Compression.mass e.a e.g + Compression.mass e.a e.h)^2 ≤
      4*e.a^2+2*e.K*(e.K-e.z)+(6/25)*e.a^2*(e.z/e.K))
    (ht : Affine e.a e.z k r v w) : L < benchmark := by
  by_contra! hl
  have hz : 0 < 1-e.a^2-e.z^2 := by linarith only [e.circle,e.marked.cpos]
  have hs' : 0 < k^2*disc k r v w := by rw [← hc.discr]; exact hc.domain.disc
  have hu := Real.sq_sqrt (mul_pos hz hs').le
  have hp := guarded e.marked.gpos hc.length hu ht
  have hf : e.marked.cost = (r+v)*k := by unfold Pair.cost; rw [hr,hv]; ring
  have ht' : 0 < 1-e.z^2 := by linarith only [hz,sq_nonneg e.a]
  have he := height e hr hv hs hc
  dsimp only at he hp
  apply sufficient (p := 6/5) (M := 1) (N := e.left.q+e.right.q) e h hl
    (by norm_num) (by norm_num) (by simp) (replace_radius hc hm)
  unfold surplus
  rw [hf]
  apply le_of_mul_le_mul_left _ (mul_pos e.marked.gpos ht')
  linarith only [hp,congrArg (fun x : ℝ => (upper e.a e.z+36/25-24/5*e.a)*x) he]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
