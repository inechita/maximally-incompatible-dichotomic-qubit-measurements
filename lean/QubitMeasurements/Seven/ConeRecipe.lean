import QubitMeasurements.Seven.ConeWitness

/-!
# Finite certificates of cone coverage by choosing a minimum

A branch p is valid whenever the slack at its pivot is minimal among
the indicated pivots. Each generator coefficient is one slack or a
difference from this minimum. Every branch must reconstruct every
free sample, even in a tie. The integer check includes all basis
directions of the linear section, not just its interior witness.
-/

namespace QubitSettings.Seven.Census.Cone

open Interpolation
open QubitSettings.Seven.Census.Positive (value)

structure Chart (n b : ℕ) where
  weights : Fin n → ℕ
  pivot : Fin (b + 1) → Word
  pick : Fin (b + 1) → Fin n → Word
  subtract : Fin n → Bool
  separators : ℕ

namespace Chart

variable {n b : ℕ} (p : Chart n b)

def separator (i j : Fin n) : Word :=
  Fin.ofNat 64 ((p.separators >>> (6 * (n * i.val + j.val))) % 64)

def linear (a : Fin 11) (d : Fin (b + 1)) (i : Fin n) (k : Fin 22) : ℤ :=
  table a (p.pick d i) k - if p.subtract i then table a (p.pivot d) k else 0

def Good (a : Fin 11) (m : ℕ) : Prop :=
  (∀ i, safe a (p.weights i) = true) ∧
  (∀ i, ∀ k : Fin 22, m.testBit k.val = false → value (p.weights i) k = 0) ∧
  (∀ d i, p.subtract i = true → ∃ j, p.pick d i = p.pivot j) ∧
  (∀ d, ∀ s : Fin 22, m.testBit s.val = true → ∀ k : Fin 22, m.testBit k.val = true →
    (∑ i, p.linear a d i k * value (p.weights i) s) = if k = s then 1 else 0) ∧
  ∀ i j, 2048 < slot a (p.weights j) (p.separator i j) ∧
    (i ≠ j → slot a (p.weights i) (p.separator i j) = 2048)

instance (a : Fin 11) (m : ℕ) : Decidable (p.Good a m) := by
  unfold Good
  infer_instance

end Chart

end QubitSettings.Seven.Census.Cone
