import QubitMeasurements

/-!
# Audit of the proved values and optimizer classifications

Amos J. Maley added the checks for seven settings.

Run `lake env lean QubitMeasurements/Audit.lean` after `lake build`.  Each line printed should list only
Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`; an incomplete proof would show
up as `sorryAx`.
-/

namespace QubitSettings

#print axioms R_two
#print axioms R_three
#print axioms R_four
#print axioms R_five_exact
#print axioms R_five_squared_greatest
#print axioms R_five
#print axioms R_five_optimizers
#print axioms R_six
#print axioms R_six_optimizers
#print axioms R_six_optimizer_gram
#print axioms R_seven
#print axioms R_seven_optimizers
#print axioms Seven.vector_value_and_unique
#print axioms Seven.Physical.threshold_and_unique
#print axioms Seven.Physical.gamma_seven
#print axioms Seven.Physical.optimal_effects

/-! The values with all definitions of the project unfolded. -/

example : IsGreatest {r : ℝ | ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 3),
    (∀ ε : Fin 2 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ 1) ∧ ∑ i, ‖x i‖ = r} (√2) := by
  simpa [maxSignedSum, normSum, R_two] using isGreatest_R 2

example : IsGreatest {r : ℝ | ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 3),
    (∀ ε : Fin 3 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ 1) ∧ ∑ i, ‖x i‖ = r} (√3) := by
  simpa [maxSignedSum, normSum, R_three] using isGreatest_R 3

example : IsGreatest {r : ℝ | ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 3),
    (∀ ε : Fin 4 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ 1) ∧ ∑ i, ‖x i‖ = r} (√13 / 2) := by
  simpa [maxSignedSum, normSum, R_four] using isGreatest_R 4

example : IsGreatest {r : ℝ | ∃ x : Fin 5 → EuclideanSpace ℝ (Fin 3),
    (∀ ε : Fin 5 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ 1) ∧ ∑ i, ‖x i‖ = r} Five.value := by
  simpa [maxSignedSum, normSum, R_five_exact] using isGreatest_R 5

example : IsGreatest {r : ℝ | ∃ x : Fin 6 → EuclideanSpace ℝ (Fin 3),
    (∀ ε : Fin 6 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ 1) ∧ ∑ i, ‖x i‖ = r} (6 / √10) := by
  simpa [maxSignedSum, normSum, R_six] using isGreatest_R 6

example : IsGreatest {r : ℝ | ∃ x : Fin 7 → EuclideanSpace ℝ (Fin 3),
    (∀ ε : Fin 7 → ℤˣ, ‖∑ i, ε i • x i‖ ≤ 1) ∧ ∑ i, ‖x i‖ = r} (4 / 3 + 1 / Real.sqrt 3) := by
  simpa [maxSignedSum, normSum, R_seven] using isGreatest_R 7

open scoped ComplexOrder

example : Seven.Physical.gamma = 3 / (4 + Real.sqrt 3) ∧
    ∀ E : Seven.Physical.Effects, (∀ i, (E i).PosSemidef ∧ (1 - E i).PosSemidef) →
      (Seven.Physical.visibility E = Seven.Physical.gamma ↔ Seven.Physical.CubeLines E) :=
  Seven.Physical.threshold_and_unique

end QubitSettings
