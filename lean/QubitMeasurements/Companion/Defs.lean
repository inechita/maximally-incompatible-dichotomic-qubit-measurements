import QubitMeasurements.Basic

/-!
# Binary qubit observables in Pauli coordinates

Amos J. Maley, *Extremal Binary Qubit Measurements*, §2. The observable
is the difference of the two effects. A parent has one effect per full
outcome word. Its signed first moments determine both marginals.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace QubitSettings.Companion

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev B := ℝ × V
abbrev Sign (g : ℕ) := Fin g → ℤˣ
variable {g : ℕ}

def bit (s : ℤˣ) : ℝ := ((s : ℤ) : ℝ)
def ident : B := (1, 0)
def Pos (b : B) : Prop := ‖b.2‖ ≤ b.1
def Binary (b : B) : Prop := |b.1| + ‖b.2‖ ≤ 1
def dir (x : V) : V := ‖x‖⁻¹ • x
def effect (a : B) (s : ℤˣ) : B := (2 : ℝ)⁻¹ • (ident + bit s • a)

def Parent (J : Sign g → B) (A : Fin g → B) : Prop :=
  (∀ s, Pos (J s)) ∧ ∑ s, J s = ident ∧ ∀ i, ∑ s, bit (s i) • J s = A i

def Compatible (A : Fin g → B) : Prop := ∃ J, Parent J A

def moments (v : Sign g → V) (i : Fin g) : V := ∑ s, bit (s i) • v s
def pairing (u x : Fin g → V) : ℝ := ∑ i, ⟪u i, x i⟫

/-- Uniform white noise uses the same scalar term for both outcomes,
including for biased measurements. -/
def noisy (w : Fin g → ℝ) (η : ℝ) (A : Fin g → B) (i : Fin g) : B :=
  (η * w i) • A i

def ray (w : Fin g → ℝ) (η : ℝ) : Prop := 0 ≤ η ∧ ∀ i, η * w i ≤ 1

def visibilities (w : Fin g → ℝ) (A : Fin g → B) : Set ℝ :=
  {η | ray w η ∧ Compatible (noisy w η A)}

def sharp (u : Fin g → V) (i : Fin g) : B := (0, u i)

@[simp] lemma bit_one : bit 1 = 1 := by norm_num [bit]
@[simp] lemma bit_neg (s : ℤˣ) : bit (-s) = -bit s := by simp [bit]

end QubitSettings.Companion
