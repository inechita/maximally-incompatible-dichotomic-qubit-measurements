import QubitMeasurements.Seven.ConeNormalProof

/-!
# Shared slack rays and their Gram directions

Each slack uses one base-sixteen digit per sign pair. The second code
gives the constant and pair coefficients of four times this slack,
shifted by four. It is checked once on all 64 words and can then be
restricted to any of the eleven chamber templates.
-/

namespace QubitSettings.Seven.Census.Thirteen

open Cone Interpolation
open scoped Matrix

def digit (p : ℕ) (t : Fin 64) : ℕ := (p >>> (4 * t.val)) % 16

noncomputable def point (p : ℕ) : Vec := fun t => (digit p t : ℝ)

def coeff (z : ℕ) (k : Fin 22) : ℤ :=
  (((z >>> (4 * k.val)) % 16 : ℕ) : ℤ) - 4

def direction (z : ℕ) (k : Fin 22) : ℤ := -coeff z k

def Fits (p z : ℕ) : Prop :=
  (∀ t : Fin 64, ∑ k, feature t (pairs k).1 (pairs k).2 * coeff z k =
    4 * (digit p t : ℤ)) ∧
  (∀ k : Fin 22, k ≠ 0 → |direction z k| ≤ 4) ∧
  ∃ k : Fin 22, k ≠ 0 ∧ |direction z k| = 1

instance (p z : ℕ) : Decidable (Fits p z) := by
  unfold Fits
  infer_instance

variable {p z : ℕ}

theorem Fits.expand (h : Fits p z) :
    V *ᵥ (fun k => (coeff z k : ℝ)) = (4 : ℝ) • point p := by
  funext t
  change ∑ k, (feature t (pairs k).1 (pairs k).2 : ℝ) * (coeff z k : ℝ) =
    4 * (digit p t : ℝ)
  exact_mod_cast h.1 t

/-- Recover the slack from its samples on any template. -/
theorem Fits.extend (h : Fits p z) (a : Fin 11) (t : Fin 64) :
    point p t = ∑ k, (table a t k : ℝ) * point p (tope a k) := by
  have hc : chamber (tope a) *ᵥ (fun k => (coeff z k : ℝ)) =
      (4 : ℝ) • (fun j => point p (tope a j)) := by
    funext j
    exact congrFun h.expand (tope a j)
  have hh := h.expand
  rw [← reproduce (table a) (tope a) (integer_rows a), ← Matrix.mulVec_mulVec,
    hc, Matrix.mulVec_smul] at hh
  exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) (congrFun hh.symm t)

/-- For a pair coordinate, orthogonality gives the signed Gram direction
divided by eight. Position zero encodes the constant and is excluded. -/
theorem Fits.gram (h : Fits p z) (k : Fin 22) (_hk : k ≠ 0) :
    off (point p) (pairs k).1 (pairs k).2 = (direction z k : ℝ) / 8 := by
  have hh := congrArg (fun v => Vᵀ *ᵥ v) h.expand
  rw [Matrix.mulVec_mulVec, orthogonal, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hh
  have he := congrFun hh k
  change 64 * (coeff z k : ℝ) =
    4 * ∑ t, (feature t (pairs k).1 (pairs k).2 : ℝ) * point p t at he
  simp only [off, direction, Int.cast_neg]
  simp_rw [mul_comm (point p _) _]
  linarith only [he]

theorem Fits.primitive (h : Fits p z) :
    ∃ k : Fin 22, k ≠ 0 ∧ |direction z k| = 1 := h.2.2

end QubitSettings.Seven.Census.Thirteen
