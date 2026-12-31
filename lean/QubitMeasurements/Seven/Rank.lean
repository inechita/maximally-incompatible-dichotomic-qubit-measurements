import QubitMeasurements.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank-three obstruction in Proposition 4.1

A four-by-four cross minor of a Gram matrix factors through three
coordinates. The chosen row and column sets need not coincide.
-/

namespace QubitSettings.Seven

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The rank test also applies to lists of linear combinations of columns. -/
theorem cross_minor_zero (u v : Fin 4 → V) :
    (Matrix.of fun i j => inner ℝ (u i) (v j)).det = 0 := by
  let A : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i k => u i k
  let B : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun k j => v j k
  have hf : (Matrix.of fun i j => inner ℝ (u i) (v j)) = A * B := by
    ext i j
    simp [A, B, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [hf]
  by_contra hn
  have hh := (Matrix.rank_mul_le_right A B).trans B.rank_le_height
  rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hh
  omega

/-- A nonzero determinant certificate may discharge this obstruction on
any two four-tuples of indices. -/
theorem no_minor {x : Fin 7 → V} (I J : Fin 4 → Fin 7)
    (h : (Matrix.of fun i j => inner ℝ (x (I i)) (x (J j))).det ≠ 0) : False :=
  h (cross_minor_zero (x ∘ I) (x ∘ J))

end QubitSettings.Seven
