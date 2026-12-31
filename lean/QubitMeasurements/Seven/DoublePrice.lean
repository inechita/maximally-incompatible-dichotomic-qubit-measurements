import QubitMeasurements.Seven.DoubleReduction

/-! A linear price on the two shared losses. No division by gaps or interpolation weights. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def edge (w x : ℝ) := hyp x (gap w x)

theorem edge_nn (w x : ℝ) : 0 ≤ edge w x := hyp_pos _ _

theorem edge_sq (w x : ℝ) : edge w x ^ 2 = x^2 + gap w x ^ 2 := hyp_sq _ _

theorem edge_upper {w x : ℝ} (hw : 0 ≤ w) : edge w x ^ 2 ≤ 2*x^2 := by
  linarith only [edge_sq w x,gap_eq w x,mul_nonneg hw (gap_nonneg w x)]

theorem ball_tangent {x m : ℝ} (h : x^2 + m^2 ≤ 1) : 24*x + 7*m ≤ 25 := by
  linarith only [h,sq_nonneg (x-24/25),sq_nonneg (m-7/25)]

variable {a c d n v m f g h : ℝ}

theorem Chart.plain (b : Chart a c d n v m f g h) :
    f ≤ edge c a ∧ g ≤ edge a n ∧ h ≤ max (edge a d) (edge c d) := by
  obtain ⟨t,s,_,ht,hs,hs',hg,hh,_⟩ := b.joint
  refine ⟨?_,?_,?_⟩
  · nlinarith only [edge_nn c a,edge_sq c a,b.first]
  · nlinarith only [edge_nn a n,edge_sq a n,hg,mul_le_mul_of_nonneg_left ht (gap_nonneg a n)]
  · have hx : h^2 ≤ edge a d ^ 2*s + edge c d ^ 2*(1-s) := by
      rw [edge_sq,edge_sq]
      linarith
    rcases le_total (edge a d) (edge c d) with he|he
    · rw [max_eq_right he]
      nlinarith only [edge_nn c d,hx,mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (edge_nn a d) he 2) hs]
    · rw [max_eq_left he]
      nlinarith only [edge_nn a d,hx,mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (edge_nn c d) he 2) (sub_nonneg.mpr hs')]

theorem Chart.price (b : Chart a c d n v m f g h) (r : ℝ) (hr : 0 ≤ r)
    (hg : 2 * edge a n * r ≤ gap a n)
    (hh : 2 * edge a d * gap a d * r ≤ gap a d ^ 2 - gap c d ^ 2) :
    cut + r * (a + gap a n + gap a d + 7/24*m - 25/24) ≤
      edge c a + m + edge a n + edge a d := by
  obtain ⟨t,s,_,ht,_,hs',h1,h2,h3⟩ := b.joint
  have hG : 0 < edge a n := by linarith only [b.lens.gpos,b.plain.2.1]
  have hD : 0 < edge a d := by
    have hd := b.flip
    unfold edge hyp
    positivity
  have h4 : g + r*(gap a n-t) ≤ edge a n := by
    apply le_of_mul_le_mul_left _ hG
    linarith only [mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr ht),h1,
      sq_nonneg (edge a n-g),edge_sq a n]
  have h5 : h + r*(gap a d-gap a d*s) ≤ edge a d := by
    apply le_of_mul_le_mul_left _ hD
    linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hs'),h2,
      sq_nonneg (edge a d-h),edge_sq a d]
  linarith only [mul_le_mul_of_nonneg_left (ball_tangent h3) hr, h4,h5,
    b.lens.compete,b.plain.1]

end

end QubitSettings.Seven.Census.Thirteen.Doubled
