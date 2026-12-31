import QubitMeasurements.Basic

/-!
# The values of `R_g` for `g = 5, 7, 8, 9`: open statements

**Nothing in this file is proved.**  Each statement ends in `sorry` and records the value suggested by
a numerical optimization.  No other file of the project imports this one.
-/

namespace QubitSettings

/-- *Not proved.*  `R₅ ≈ 1.844454` is the largest real root of an even polynomial of degree `22` with
integer coefficients; equivalently, `R₅²` is the largest of the three real roots of a polynomial of
degree `11`. -/
theorem R_five :
    IsGreatest
      {r : ℝ | 4096 * r ^ 22 - 149504 * r ^ 20 + 2273088 * r ^ 18 - 19266896 * r ^ 16
        + 103412864 * r ^ 14 - 370167904 * r ^ 12 + 875944512 * r ^ 10 - 1278013064 * r ^ 8
        + 996522896 * r ^ 6 - 405658244 * r ^ 4 + 421404504 * r ^ 2 - 396011825 = 0}
      (R 5) := by
  sorry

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
