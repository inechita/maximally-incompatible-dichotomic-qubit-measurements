import QubitMeasurements.Seven.ConeNormal
import QubitMeasurements.Seven.ConeGram

/-!
# The primitive codes give the actual off-diagonal coordinates

Four times the slack has integral coefficients on the 22 sign characters.
Orthogonality thus gives one eighth of each stored signed direction.
-/

namespace QubitSettings.Seven.Census.Cone.Normal

open Interpolation
open scoped Matrix

variable {a : Fin 11} {w z : ℕ}

theorem Fits.expand (h : Fits a w z) :
    V *ᵥ (fun k => (coeff z k : ℝ)) = (4 : ℝ) • vector a w := by
  have hc : chamber (tope a) *ᵥ (fun k => (coeff z k : ℝ)) =
      (4 : ℝ) • (fun j => (Positive.value w j : ℝ)) := by
    funext j
    change ∑ k, (feature (tope a j) (pairs k).1 (pairs k).2 : ℝ) * (coeff z k : ℝ) =
      4 * (Positive.value w j : ℝ)
    exact_mod_cast h.1 j
  rw [← reproduce (table a) (tope a) (integer_rows a), ← Matrix.mulVec_mulVec,
    hc, Matrix.mulVec_smul]
  rfl

theorem Fits.gram (h : Fits a w z) (k : Fin 22) (hk : k ≠ 0) :
    off (vector a w) (pairs k).1 (pairs k).2 = (direction z k : ℝ) / 8 ∧
      |direction z k| ≤ 1 := by
  refine ⟨?_, h.2.1 k hk⟩
  have hh := congrArg (fun v => Vᵀ *ᵥ v) h.expand
  rw [Matrix.mulVec_mulVec, orthogonal, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hh
  have he := congrFun hh k
  change 64 * (coeff z k : ℝ) =
    4 * ∑ t, (feature t (pairs k).1 (pairs k).2 : ℝ) * vector a w t at he
  simp only [off, direction, Int.cast_neg]
  simp_rw [mul_comm (vector a w _) _]
  linarith only [he]

/-- A signed unit coordinate precludes any further integral common divisor. -/
theorem Fits.primitive (h : Fits a w z) :
    ∃ k : Fin 22, k ≠ 0 ∧ |direction z k| = 1 := h.2.2

end QubitSettings.Seven.Census.Cone.Normal
