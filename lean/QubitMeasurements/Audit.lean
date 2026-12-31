import QubitMeasurements.MainResults

/-!
# Audit of the proved values

Run `lake env lean QubitMeasurements/Audit.lean` after `lake build`.  Each line printed should list only
Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`; an incomplete proof would show
up as `sorryAx`.
-/

namespace QubitSettings

#print axioms R_two
#print axioms R_three
#print axioms R_four
#print axioms R_six

/-! The same four values with all definitions of the project unfolded. -/

example : IsGreatest {r : ℝ | ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 3),
    (∀ ε : Fin 2 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ 1) ∧ ∑ i, ‖x i‖ = r} (√2) := by
  simpa [maxSignedSum, normSum, R_two] using isGreatest_R 2

example : IsGreatest {r : ℝ | ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 3),
    (∀ ε : Fin 3 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ 1) ∧ ∑ i, ‖x i‖ = r} (√3) := by
  simpa [maxSignedSum, normSum, R_three] using isGreatest_R 3

example : IsGreatest {r : ℝ | ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 3),
    (∀ ε : Fin 4 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ 1) ∧ ∑ i, ‖x i‖ = r} (√13 / 2) := by
  simpa [maxSignedSum, normSum, R_four] using isGreatest_R 4

example : IsGreatest {r : ℝ | ∃ x : Fin 6 → EuclideanSpace ℝ (Fin 3),
    (∀ ε : Fin 6 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ 1) ∧ ∑ i, ‖x i‖ = r} (6 / √10) := by
  simpa [maxSignedSum, normSum, R_six] using isGreatest_R 6

end QubitSettings
