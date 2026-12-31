import QubitMeasurements.Seven.TenReduced84

/-!
# Seven binary qubit measurements

Amos J. Maley, *Seven Binary Qubit Measurements: Exact White-Noise Threshold and Uniqueness*,
Theorem 1.1 (https://doi.org/10.5281/zenodo.25737835). The definitions of the vector problem
and the four- and six-setting results are due to Ion Nechita and Monique Laurent.

The corresponding statement for binary qubit effects, including biased or unsharp effects, is
`Seven.Physical.threshold_and_unique`. It uses fair-coin white noise.
-/

namespace QubitSettings

/-- The seven-setting conjecture in its original vector normalization. -/
theorem R_seven : R 7 = 4 / 3 + 1 / √3 :=
  Seven.R_seven

/-- Every maximizer is the axes-and-diagonals witness up to one proper rotation,
permutation of the settings and independent outcome swaps, and conversely. -/
theorem R_seven_optimizers (x : Fin 7 → EuclideanSpace ℝ (Fin 3)) (hx : maxSignedSum x ≤ 1) :
    normSum x = R 7 ↔ Seven.Rotated x Seven.witness :=
  Seven.vector_value_and_unique.2 x hx

end QubitSettings
