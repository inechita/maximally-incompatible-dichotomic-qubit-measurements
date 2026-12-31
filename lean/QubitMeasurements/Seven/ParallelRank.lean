import QubitMeasurements.Seven.MinorOrthogonal

/-!
# Parallel vectors from a common orthogonal pair

The mixed Gram determinant factors through the squared area of the
first two vectors. The remaining sign test needs no division by a
length or a pairing, so it includes vanishing vectors and zero products.
-/

namespace QubitSettings.Seven.Census.Parallel

local notation "V3" => EuclideanSpace ℝ (Fin 3)

noncomputable def area (a b : V3) : ℝ :=
  inner ℝ a a * inner ℝ b b - inner ℝ a b * inner ℝ a b

theorem independent {a b : V3} (h : area a b ≠ 0) : LinearIndependent ℝ ![a, b] := by
  apply linearIndependent_fin2.mpr
  change b ≠ 0 ∧ ∀ r : ℝ, r • b ≠ a
  constructor
  · intro hb
    exact h (by simp [area, hb])
  · intro r he
    apply h
    rw [← he]
    simp only [area, real_inner_smul_left, real_inner_smul_right]
    ring

/-- The degenerate identity holds even when the first vector is zero. -/
theorem collapse {a b : V3} (h : area a b = 0) :
    (inner ℝ a a) • b = (inner ℝ a b) • a := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a b]
  unfold area at h
  linear_combination inner ℝ a a * h

/-- The mixed minor vanishes in three dimensions, independently of the
choice of the auxiliary vector p and of the rank of the first pair. -/
theorem mixed_zero {a b u v p : V3}
    (hau : inner ℝ a u = 0) (hav : inner ℝ a v = 0)
    (hbu : inner ℝ b u = 0) (hbv : inner ℝ b v = 0) :
    area a b * (inner ℝ u u * inner ℝ v p - inner ℝ u p * inner ℝ u v) = 0 := by
  have h := cross_minor_zero ![a, b, u, v] ![a, b, u, p]
  rw [Minor.expand] at h
  simpa [area, Minor.two, real_inner_comm a b, real_inner_comm u v,
    real_inner_comm a u, real_inner_comm a v, real_inner_comm b u, real_inner_comm b v,
    hau, hav, hbu, hbv] using h

theorem parallel_sign {a b u v p : V3} (h : area a b ≠ 0)
    (hau : inner ℝ a u = 0) (hav : inner ℝ a v = 0)
    (hbu : inner ℝ b u = 0) (hbv : inner ℝ b v = 0) :
    0 ≤ inner ℝ u v * inner ℝ u p * inner ℝ v p := by
  have hm := mixed_zero (p := p) hau hav hbu hbv
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left h)
  rw [mul_comm (inner ℝ u v), ← he, mul_assoc, ← sq]
  exact mul_nonneg real_inner_self_nonneg (sq_nonneg _)

end QubitSettings.Seven.Census.Parallel
