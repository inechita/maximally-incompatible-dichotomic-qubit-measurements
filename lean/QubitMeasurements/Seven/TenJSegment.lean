import QubitMeasurements.Seven.TenJLinear

/-! Eliminate the axial interval by a single pair of tangent prices
for the normalized radical. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
noncomputable section
open Compression
set_option maxHeartbeats 4000000

variable {a K z k r v w p d l h L : ℝ}

theorem tangent {Z D B : ℝ} (hb : 0 ≤ B) (hz : 0 < z)
    (he : z^2 = k^2*Z) (hd : 0 ≤ D) (hp : 0 ≤ p) (hq : 0 ≤ d)
    (ht : D ≤ 4*p*d*Z) :
    √(B*(k^2*D)) ≤ z*(p+d*B) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow z]
  have hs := mul_le_mul_of_nonneg_left ht (mul_nonneg hb (sq_nonneg k))
  linarith only [hs,congrArg (fun q : ℝ => 4*p*d*B*q) he,
    mul_nonneg (sq_nonneg z) (sq_nonneg (p-d*B))]

def quadratic (a z k r v w p d : ℝ) :=
  let s := 2*v*k^2
  let j := coeff r v s
  (2-w)*(j*(p+d*(1-a^2-z^2))-a*((1-z^2)-j*(1-s)))

def axial (z k r v w p d a : ℝ) :=
  surplus a ((r+v)*k) (upper a z) (6/5) (1-z^2) (quadratic a z k r v w p d)

def Segment (l h z k r v w p d : ℝ) : Prop :=
  let q := axial z k r v w p d
  0 ≤ p ∧ 0 ≤ d ∧ disc k r v w ≤ 4*p*d*radial k r v ∧
    Samples (q l) (q ((3*l+h)/4)) (q ((l+h)/2)) (q ((l+3*h)/4)) (q h)

theorem Segment.positive (hs : Segment l h z k r v w p d)
    (hl : l ≤ a) (hu : a ≤ h) : 0 < axial z k r v w p d a := by
  let s := 2*v*k^2
  let j := coeff r v s
  let n₀ := (2-w)*j*(p+d*(1-z^2))
  let n₁ := -(2-w)*((1-z^2)-j*(1-s))
  let n₂ := -(2-w)*j*d
  obtain ⟨c₀,c₁,c₂,c₃,c₄,hq⟩ := surplus_coefficients ((r+v)*k)
    (6/5) (1-z^2) (2-2*z) (2+1307/1000*z) n₀ n₁ n₂
  have he (x : ℝ) : axial z k r v w p d x = Poly x c₀ c₁ c₂ c₃ c₄ := by
    rw [← hq]
    unfold axial
    rw [show upper x z = 2-2*z+(2+1307/1000*z)*x^2 by unfold upper; ring]
    rw [show quadratic x z k r v w p d = n₀+n₁*x+n₂*x^2 by
      unfold quadratic n₀ n₁ n₂ j s
      ring]
  have hf := hs.2.2.2
  simp only [he] at hf
  rw [he]
  exact poly_samples hl hu hf

theorem Segment.strict (e : Flow L) (hw : Window e.toFrame)
    (hr : e.marked.α = r*k) (hv : e.marked.β = v*k)
    (hs : e.marked.β*e.ξ = 2*v*k^2) (hc : Cube e.a e.K e.z k r v w)
    (hm : (Compression.mass e.a e.g + Compression.mass e.a e.h)^2 ≤
      4*e.a^2+2*e.K*(e.K-e.z)+(6/25)*e.a^2*(e.z/e.K))
    (ht : Segment l h e.z k r v w p d) (hl : l ≤ e.a) (hu : e.a ≤ h) :
    L < benchmark := by
  by_contra! hb
  have hz : 0 < 1-e.a^2-e.z^2 := by linarith only [e.circle,e.marked.cpos]
  have hd : 0 ≤ disc k r v w := by
    have hk : 0 < k := by linarith only [hc.low]
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hk)
    rw [← hc.discr]
    exact hc.domain.disc.le
  have hj : 0 < coeff r v (2*v*k^2) := by
    unfold coeff
    linarith only [hc.order,mul_lt_mul_of_pos_left hc.domain.sign hc.left]
  have hq := tangent hz.le e.marked.gpos hc.length hd ht.1 ht.2.1 ht.2.2.1
  have he := height e hr hv hs hc
  have hp : 0 < 1-e.z^2 := by linarith only [hz,sq_nonneg e.a]
  refine sufficient (p := 6/5) (N := quadratic e.a e.z k r v w p d)
    e hw hb (by norm_num) hp ?_ (replace_radius hc hm) ?_
  · apply le_of_mul_le_mul_left _ e.marked.gpos
    dsimp only [quadratic]
    have hw' : 0 < 2-w := by linarith only [hc.weak]
    linarith only [he,mul_le_mul_of_nonneg_left hq (mul_pos hw' hj).le]
  · rw [show e.marked.cost = (r+v)*k by unfold Pair.cost; rw [hr,hv]; ring]
    exact (ht.positive hl hu).le

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
