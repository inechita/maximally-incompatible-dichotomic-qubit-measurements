import QubitMeasurements.FiveRoot.Value

/-!
# Remaining open statements about `R_g`

**Nothing in this file is proved.**  Each statement ends in `sorry` and records the value suggested by
a numerical optimization.  No other file of the project imports this one.
-/

namespace QubitSettings

/-- *Not proved.*  `R₇ = 4/3 + 1/√3 ≈ 1.910684`, the value of the configuration formed by the three
coordinate axes and the four body diagonals of a cube. -/
theorem R_seven : R 7 = 4 / 3 + 1 / √3 := by
  sorry

/-- *Not proved.*  `R₈ ≈ 1.9222227566`.  No closed form is known. -/
theorem R_eight : |R 8 - 1.9222227566| < 1 / 10 ^ 9 := by
  sorry

/-- *Not proved.*  `R₉ = (3√6 - 2√3)/2 ≈ 1.942184`, the value of the configuration formed by the three
coordinate axes and the six face diagonals of a cube. -/
theorem R_nine : R 9 = (3 * √6 - 2 * √3) / 2 := by
  sorry

end QubitSettings
