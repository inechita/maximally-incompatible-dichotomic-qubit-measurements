import QubitMeasurements.Seven.PositiveSound
import QubitMeasurements.Seven.ConeBase

/-!
# Checking nonnegativity of a ray on all 64 words

The positive-record check from Appendix I used a strict inequality off
the chamber. Rays can have additional zeros. Here we shift all digits
by 2048 and omit the chamber padding.
-/

namespace QubitSettings.Seven.Census.Cone

open Interpolation
open QubitSettings.Seven.Census.Positive (column weight value units shifted offset)

def flat (a : Fin 11) (w : ℕ) : ℕ :=
  (offset w + 1) * units + ∑ k, column a k * weight w k

def safe (a : Fin 11) (w : ℕ) : Bool :=
  (flat a w &&& (2048 * units)) == 2048 * units

def slot (a : Fin 11) (w : ℕ) (t : Word) : ℕ :=
  offset w + 1 + ∑ k, shifted a t k * weight w k

theorem slot_eq (a : Fin 11) (w : ℕ) (t : Word) :
    (slot a w t : ℤ) = 2048 + ∑ j, table a t j * value w j := by
  have h := Positive.digit_eq a w t
  unfold slot
  unfold Positive.digit at h
  omega

theorem slot_lt (a : Fin 11) (w : ℕ) (t : Word) : slot a w t < 4096 := by
  have h : ∑ k, shifted a t k * weight w k ≤ 3 * ∑ k, weight w k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ ?_
    unfold shifted
    omega
  have htotal := Positive.total_le w
  unfold slot offset
  omega

theorem flat_eq (a : Fin 11) (w : ℕ) : flat a w = Positive.encode (slot a w) := by
  have h := Positive.combination_eq a w
  have h' : Positive.combination a w + units = flat a w + Positive.padding a := by
    unfold flat Positive.combination
    ring
  have h'' : Positive.encode (Positive.digit a w) + units =
      Positive.encode (slot a w) + Positive.padding a := by
    rw [Positive.units_eq, Positive.padding_eq, Positive.encode, Positive.encode,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Positive.digit, slot]
    ring
  rw [h, h''] at h'
  exact (Nat.add_right_cancel h').symm

noncomputable def vector (a : Fin 11) (w : ℕ) : Vec :=
  extend a (fun k => (value w k : ℝ))

theorem vector_eq (a : Fin 11) (w : ℕ) (t : Word) :
    vector a w t = ((∑ k, table a t k * value w k : ℤ) : ℝ) := by
  simp [vector, extend]

theorem vector_nonneg {a : Fin 11} {w : ℕ} (h : safe a w = true) (t : Word) :
    0 ≤ vector a w t := by
  have hm : 2048 * units = Positive.marks := by
    rw [Positive.marks, Positive.encode, Positive.units_eq, Finset.mul_sum]
  simp only [safe, beq_iff_eq, flat_eq, hm] at h
  have hh := Positive.marks_test (slot_lt a w) h t
  have he := slot_eq a w t
  have hn : 0 ≤ ∑ k, table a t k * value w k := by omega
  rw [vector_eq]
  exact_mod_cast hn

end QubitSettings.Seven.Census.Cone
