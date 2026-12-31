import QubitMeasurements.Seven.ConeNormalized
import QubitMeasurements.Seven.Rank

/-!
# The Gram block for a signed minor certificate

The row and column lists are ordered. They may overlap or contain
repetitions. Vanishing uses only the dimension of the ambient space.
-/

namespace QubitSettings.Seven.Census.Minor

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The actual cross Gram block, including squared norms on shared indices. -/
noncomputable def block (x : Fin 7 → V3) (I J : Fin 4 → Fin 7) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => inner ℝ (x (I i)) (x (J j))

theorem block_det (x : Fin 7 → V3) (I J : Fin 4 → Fin 7) : (block x I J).det = 0 :=
  cross_minor_zero (x ∘ I) (x ∘ J)

end QubitSettings.Seven.Census.Minor
