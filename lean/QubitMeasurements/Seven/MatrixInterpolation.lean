import QubitMeasurements.Seven.Templates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The chamber interpolation formula

In Maley, Appendix I, the 64 rows carry the constant and all 21 quadratic
sign features. Flipping a single free sign cancels each cross term in the
column Gram matrix. Thus any exact reproduction from 22 chamber rows
certifies their invertibility and determines the full interpolation matrix.
-/

namespace QubitSettings.Seven.Census.Interpolation

open scoped Matrix

/-- The repeated index gives the constant, followed by the lexicographic pairs. -/
def pairs : Fin 22 → Fin 7 × Fin 7 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6),
    (4, 5), (4, 6), (5, 6)]

theorem pairs_spec : ∀ i j : Fin 7, (∃ k, pairs k = (i, j)) ↔
    (i = 0 ∧ j = 0) ∨ i < j := by
  decide +kernel

noncomputable def V : Matrix (Fin 64) (Fin 22) ℝ :=
  Matrix.of fun t k => (feature t (pairs k).1 (pairs k).2 : ℝ)

noncomputable def chamber (u : Fin 22 → Fin 64) : Matrix (Fin 22) (Fin 22) ℝ :=
  Matrix.of fun k l => V (u k) l

noncomputable def coefficients (e : Fin 64 → Fin 22 → ℤ) : Matrix (Fin 64) (Fin 22) ℝ :=
  Matrix.of fun t k => (e t k : ℝ)

private theorem sign_square : ∀ d : ℤˣ, (d : ℤ) * (d : ℤ) = 1 := by decide +kernel

theorem constant (t : Fin 64) : V t 0 = 1 := by
  change (((Slack.word t 0 : ℤ) * (Slack.word t 0 : ℤ) : ℤ) : ℝ) = 1
  rw [sign_square, Int.cast_one]

private theorem diagonal (t : Fin 64) (k : Fin 22) : V t k * V t k = 1 := by
  have h (s : ℤˣ) : (s : ℤ) * (s : ℤ) = 1 := sign_square s
  have he : feature t (pairs k).1 (pairs k).2 * feature t (pairs k).1 (pairs k).2 = 1 := by
    unfold feature
    rw [mul_mul_mul_comm, h, h, one_mul]
  unfold V
  simp only [Matrix.of_apply]
  exact_mod_cast he

/-- Flip coordinate a+1, leaving the representative's first sign positive. -/
private def flip (a : Fin 6) (t : Fin 64) : Fin 64 :=
  Fin.ofNat 64 (t.val ^^^ (2 ^ (5 - a.val)))

private theorem flip_twice : ∀ a t, flip a (flip a t) = t := by decide +kernel

private def flipPerm (a : Fin 6) : Equiv.Perm (Fin 64) where
  toFun := flip a
  invFun := flip a
  left_inv := flip_twice a
  right_inv := flip_twice a

private def delta (a : Fin 6) (i : Fin 7) : ℤ := if i = a.succ then -1 else 1

set_option maxHeartbeats 3500000 in
private theorem word_flip : ∀ a t i, (Slack.word (flip a t) i : ℤ) =
    delta a i * (Slack.word t i : ℤ) := by
  decide +kernel

private def character (a : Fin 6) (k : Fin 22) : ℤ :=
  delta a (pairs k).1 * delta a (pairs k).2

set_option maxHeartbeats 3000000 in
private theorem separate : ∀ k l : Fin 22, k ≠ l →
    ∃ a, character a k * character a l = -1 := by
  decide +kernel

private theorem V_flip (a : Fin 6) (t : Fin 64) (k : Fin 22) :
    V (flip a t) k = (character a k : ℝ) * V t k := by
  simp only [V, Matrix.of_apply, feature, character, word_flip, Int.cast_mul]
  ring

/-- Orthogonality is independent of any selected chamber or cone. -/
theorem orthogonal : Vᵀ * V = (64 : ℝ) • (1 : Matrix (Fin 22) (Fin 22) ℝ) := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  by_cases h : k = l
  · subst l
    simp [diagonal]
  obtain ⟨a, ha⟩ := separate k l h
  have hv : (character a k : ℝ) * (character a l : ℝ) = -1 := by exact_mod_cast ha
  have hz : (∑ t, V t k * V t l) = -∑ t, V t k * V t l := by
    calc
      _ = ∑ t, V (flip a t) k * V (flip a t) l :=
        (Equiv.sum_comp (flipPerm a) (fun t => V t k * V t l)).symm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [V_flip, V_flip, mul_mul_mul_comm, hv, neg_one_mul]
  rw [if_neg h, mul_zero]
  linarith only [hz]

variable (e : Fin 64 → Fin 22 → ℤ) (u : Fin 22 → Fin 64)
    (h : ∀ (t : Fin 64) (i j : Fin 7), ∑ k, e t k * feature (u k) i j = feature t i j)

include h

theorem reproduce : coefficients e * chamber u = V := by
  ext t l
  simp only [Matrix.mul_apply, coefficients, chamber, V, Matrix.of_apply]
  exact_mod_cast h t (pairs l).1 (pairs l).2

/-- A left inverse without computing a determinant. -/
theorem left_inverse : ((64 : ℝ)⁻¹ • (Vᵀ * coefficients e)) * chamber u = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_assoc, reproduce e u h, orthogonal, inv_smul_smul₀]
  norm_num

theorem chamber_unit : IsUnit (chamber u) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse (left_inverse e u h))

theorem matrix_formula : coefficients e = V * (chamber u)⁻¹ := by
  have hu := Matrix.isUnit_det_of_left_inverse (left_inverse e u h)
  rw [← reproduce e u h, Matrix.mul_nonsing_inv_cancel_right _ _ hu]

end QubitSettings.Seven.Census.Interpolation
