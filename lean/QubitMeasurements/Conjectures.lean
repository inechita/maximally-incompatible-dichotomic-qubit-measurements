import QubitMeasurements.FiveRoot.Value
import QubitMeasurements.SevenResults

/-!
# Remaining open statements about `R_g`

The five- and seven-setting statements are proved in `FiveRoot/Value.lean` and `SevenResults.lean`.
The two conjectures below are excluded from the default build.
-/

namespace QubitSettings

/-- *Not proved.*  `R₈ ≈ 1.9222227566`.  No closed form is known. -/
theorem R_eight : |R 8 - 1.9222227566| < 1 / 10 ^ 9 := by
  sorry

/-- *Not proved.*  `R₉ = (3√6 - 2√3)/2 ≈ 1.942184`, the value of the configuration formed by the three
coordinate axes and the six face diagonals of a cube. -/
theorem R_nine : R 9 = (3 * √6 - 2 * √3) / 2 := by
  sorry

end QubitSettings
