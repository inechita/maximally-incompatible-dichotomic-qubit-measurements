import QubitMeasurements.Seven.ConeRecipe

/-!
# Integer direction certificates for the explicit local rays

Digit zero is the constant coefficient. The remaining base-eight digits
encode the signed pair coordinates (shifted by one) in lexicographic order.
The checked coefficient vector represents four times the full slack.
-/

namespace QubitSettings.Seven.Census.Cone.Normal

open Interpolation

def coeff (z : ℕ) (k : Fin 22) : ℤ :=
  (((z >>> (3 * k.val)) % 8 : ℕ) : ℤ) - 1

def direction (z : ℕ) (k : Fin 22) : ℤ := -coeff z k

def Fits (a : Fin 11) (w z : ℕ) : Prop :=
  (∀ j, ∑ k, feature (tope a j) (pairs k).1 (pairs k).2 * coeff z k =
    4 * Positive.value w j) ∧
  (∀ k : Fin 22, k ≠ 0 → |direction z k| ≤ 1) ∧
  ∃ k : Fin 22, k ≠ 0 ∧ |direction z k| = 1

instance (a : Fin 11) (w z : ℕ) : Decidable (Fits a w z) := by
  unfold Fits
  infer_instance

end QubitSettings.Seven.Census.Cone.Normal
