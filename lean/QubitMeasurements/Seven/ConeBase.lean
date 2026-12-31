import QubitMeasurements.Seven.Interpolation

/-!
# Coordinate sections of a linear subspace

The constrained coordinates D need only separate zero in L. This lets us
start with a chamber, add one sign at a time, and retain lower-dimensional
sections and the zero cone. No full dimensionality is required.
-/

namespace QubitSettings.Seven.Census.Cone

abbrev Word := Fin 64
abbrev Vec := Word → ℝ
abbrev Space := Submodule ℝ Vec

def Separates (L : Space) (D : Finset Word) : Prop :=
  ∀ x ∈ L, (∀ i ∈ D, x i = 0) → x = 0

def Feasible (L : Space) (D : Finset Word) (x : Vec) : Prop :=
  x ∈ L ∧ ∀ i ∈ D, 0 ≤ x i

def Along (D : Finset Word) (x y : Vec) : Prop :=
  ∀ i ∈ D, x i = 0 → y i = 0

/-- A nonzero point whose active coordinate equations leave one line. -/
def Ray (L : Space) (D : Finset Word) (x : Vec) : Prop :=
  Feasible L D x ∧ x ≠ 0 ∧ ∀ y ∈ L, Along D x y → ∃ c : ℝ, y = c • x

def Spans (L : Space) (D : Finset Word) (R : Finset Vec) : Prop :=
  ∀ x, Feasible L D x → ∃ c : Vec → ℝ, (∀ r ∈ R, 0 ≤ c r) ∧ x = ∑ r ∈ R, c r • r

def Covers (L : Space) (D : Finset Word) (R : Finset Vec) : Prop :=
  ∀ x, Ray L D x → ∃ r ∈ R, ∃ a : ℝ, 0 < a ∧ x = a • r

end QubitSettings.Seven.Census.Cone
