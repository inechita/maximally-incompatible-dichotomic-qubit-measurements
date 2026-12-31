import QubitMeasurements.AtMostThree
import QubitMeasurements.FourAndSix

/-!
# The values of `R_g` for `g = 2, 3, 4, 6`

All four values are proved.  The statements for `g = 5, 7, 8, 9`, which are not proved, are in
`QubitMeasurements/Conjectures.lean`; nothing in this file depends on them.
-/

namespace QubitSettings

/-- `R₂ = √2`. -/
theorem R_two : R 2 = √2 := by
  simpa using R_eq_sqrt (g := 2) (by norm_num)

/-- `R₃ = √3`. -/
theorem R_three : R 3 = √3 := by
  simpa using R_eq_sqrt (g := 3) (by norm_num)

/-- `R₄ = √13 / 2`. -/
theorem R_four : R 4 = √13 / 2 :=
  (isGreatest_R 4).unique isGreatest_four

/-- `R₆ = 6 / √10`. -/
theorem R_six : R 6 = 6 / √10 :=
  (isGreatest_R 6).unique isGreatest_six

end QubitSettings
