import QubitMeasurements.Companion.Defs
import Mathlib.Analysis.Matrix.PosDef

/-!
# Qubit matrices in Pauli coordinates

The real-linear map sends `(a, v)` to `a I + v · σ`. The trace and
determinant identify its positive cone, including the rank-one boundary.
-/

noncomputable section
open scoped ComplexOrder

namespace QubitSettings.Companion

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Pauli coordinates in the order X, Y, Z, with no factor of one half. -/
def pauli : B →ₗ[ℝ] M2 where
  toFun b := !![Complex.ofReal (b.1 + b.2 2), Complex.mk (b.2 0) (-b.2 1);
    Complex.mk (b.2 0) (b.2 1), Complex.ofReal (b.1 - b.2 2)]
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring
  map_smul' r b := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
    ring

@[simp] theorem pauli_ident : pauli ident = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [pauli, ident]

theorem pauli_hermitian (b : B) : (pauli b).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [pauli]

/-- The inverse on Hermitian matrices, reading X and Y from the lower left. -/
def coordinates (H : M2) : B :=
  (((H 0 0).re + (H 1 1).re) / 2,
    WithLp.toLp 2 ![(H 1 0).re, (H 1 0).im, ((H 0 0).re - (H 1 1).re) / 2])

@[simp] theorem coordinates_pauli (b : B) : coordinates (pauli b) = b := by
  apply Prod.ext
  · simp [coordinates, pauli]
  · ext i
    fin_cases i <;> simp [coordinates, pauli]

theorem pauli_injective : Function.Injective pauli :=
  Function.LeftInverse.injective coordinates_pauli

theorem pauli_coordinates {H : M2} (h : H.IsHermitian) : pauli (coordinates H) = H := by
  have diag (i : Fin 2) : (H i i).im = 0 := by
    have e := congrArg Complex.im (h.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at e
    linarith
  have re := congrArg Complex.re (h.apply 0 1)
  have im := congrArg Complex.im (h.apply 0 1)
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at re im
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [coordinates, pauli, diag] <;> linarith

theorem exists_pauli {H : M2} (h : H.IsHermitian) : ∃ b, pauli b = H :=
  ⟨coordinates H, pauli_coordinates h⟩

theorem pauli_trace (b : B) : (pauli b).trace = Complex.ofReal (2 * b.1) := by
  rw [Matrix.trace_fin_two]
  simp [pauli]
  ring

theorem pauli_det (b : B) : (pauli b).det = Complex.ofReal (b.1 ^ 2 - ‖b.2‖ ^ 2) := by
  rw [Matrix.det_fin_two, EuclideanSpace.real_norm_sq_eq]
  apply Complex.ext <;> simp [pauli, Fin.sum_univ_succ, pow_two] <;> ring

private lemma nonneg_of_sum_prod {x y : ℝ} (hs : 0 ≤ x + y) (hp : 0 ≤ x * y) : 0 ≤ x := by
  by_contra! hx
  exact (mul_neg_of_neg_of_pos hx (by linarith : 0 < y)).not_ge hp

/-- Exact positivity criterion, including the zero matrix. -/
theorem pauli_posSemidef (b : B) : (pauli b).PosSemidef ↔ Pos b := by
  have h := pauli_hermitian b
  have hs : 2 * b.1 = h.eigenvalues 0 + h.eigenvalues 1 := by
    have e := congrArg Complex.re h.trace_eq_sum_eigenvalues
    simpa [pauli_trace, Fin.sum_univ_two, RCLike.ofReal_eq_complex_ofReal] using e
  have hp : b.1 ^ 2 - ‖b.2‖ ^ 2 = h.eigenvalues 0 * h.eigenvalues 1 := by
    have e := congrArg Complex.re h.det_eq_prod_eigenvalues
    simpa [pauli_det, pow_two, Fin.prod_univ_two, RCLike.ofReal_eq_complex_ofReal] using e
  rw [h.posSemidef_iff_eigenvalues_nonneg, Pos]
  constructor
  · intro he
    have h₀ : 0 ≤ h.eigenvalues 0 := he 0
    have h₁ : 0 ≤ h.eigenvalues 1 := he 1
    exact (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ b.1)).mp
      (by linarith [mul_nonneg h₀ h₁])
  · intro hb
    have hsum : 0 ≤ h.eigenvalues 0 + h.eigenvalues 1 := by
      linarith [(norm_nonneg _).trans hb]
    have hprod : 0 ≤ h.eigenvalues 0 * h.eigenvalues 1 := by
      rw [← hp]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    intro i
    fin_cases i
    · exact nonneg_of_sum_prod hsum hprod
    · exact nonneg_of_sum_prod (by rwa [add_comm]) (by rwa [mul_comm])

/-- The two effects of the difference observable `A`. -/
def matrixEffect (A : M2) (s : ℤˣ) : M2 := (2 : ℝ)⁻¹ • (1 + bit s • A)

def MatrixBinary (A : M2) : Prop := ∀ s, (matrixEffect A s).PosSemidef

theorem pauli_effect (b : B) (s : ℤˣ) :
    pauli (effect b s) = matrixEffect (pauli b) s := by
  simp [effect, matrixEffect]

theorem pauli_binary (b : B) : MatrixBinary (pauli b) ↔ Binary b := by
  have h : (∀ s, Pos (effect b s)) ↔ Pos (effect b 1) ∧ Pos (effect b (-1)) := by
    refine ⟨fun h => ⟨h 1, h (-1)⟩, fun h s => ?_⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact h.1
    · exact h.2
  unfold MatrixBinary
  simp_rw [← pauli_effect, pauli_posSemidef]
  rw [h, Binary, ← le_sub_iff_add_le, abs_le]
  simp [Pos, effect, ident, norm_smul]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- This definition covers arbitrary binary POVMs with observable `E - F`. -/
theorem matrixBinary_iff_effects (A : M2) : MatrixBinary A ↔
    ∃ E F : M2, E.PosSemidef ∧ F.PosSemidef ∧ E + F = 1 ∧ A = E - F := by
  constructor
  · intro h
    refine ⟨_, _, h 1, h (-1), ?_, ?_⟩ <;>
      simp only [matrixEffect, bit_neg, bit_one] <;> module
  · rintro ⟨E, F, hE, hF, hsum, rfl⟩ s
    rcases Int.units_eq_one_or s with rfl | rfl
    · suffices matrixEffect (E - F) 1 = E by rwa [this]
      rw [matrixEffect, bit_one, ← hsum]
      module
    · suffices matrixEffect (E - F) (-1) = F by rwa [this]
      rw [matrixEffect, bit_neg, bit_one, ← hsum]
      module

theorem MatrixBinary.isHermitian {A : M2} (h : MatrixBinary A) : A.IsHermitian := by
  obtain ⟨_, _, hE, hF, _, rfl⟩ := (matrixBinary_iff_effects A).mp h
  exact hE.isHermitian.sub hF.isHermitian

theorem MatrixBinary.exists_pauli {A : M2} (h : MatrixBinary A) :
    ∃ b : B, Binary b ∧ pauli b = A := by
  have e := pauli_coordinates h.isHermitian
  exact ⟨coordinates A, (pauli_binary _).mp (by rwa [e]), e⟩

variable {g : ℕ}

/-- Matrix-valued parent with prescribed differences of the two marginals. -/
def MatrixParent (J : Sign g → M2) (A : Fin g → M2) : Prop :=
  (∀ s, (J s).PosSemidef) ∧ ∑ s, J s = 1 ∧ ∀ i, ∑ s, bit (s i) • J s = A i

def MatrixCompatible (A : Fin g → M2) : Prop := ∃ J, MatrixParent J A

theorem pauli_parent (J : Sign g → B) (A : Fin g → B) :
    MatrixParent (pauli ∘ J) (pauli ∘ A) ↔ Parent J A := by
  simp only [MatrixParent, Parent, Function.comp_apply, pauli_posSemidef]
  rw [← map_sum, ← pauli_ident, pauli_injective.eq_iff]
  simp_rw [← map_smul, ← map_sum, pauli_injective.eq_iff]

/-- The quantifier on the matrix side ranges over arbitrary complex parents. -/
theorem pauli_compatible (A : Fin g → B) :
    MatrixCompatible (pauli ∘ A) ↔ Compatible A := by
  constructor
  · rintro ⟨J, hJ⟩
    refine ⟨coordinates ∘ J, (pauli_parent _ _).mp ?_⟩
    have e : pauli ∘ (coordinates ∘ J) = J :=
      funext fun s => pauli_coordinates (hJ.1 s).isHermitian
    rwa [e]
  · rintro ⟨J, hJ⟩
    exact ⟨pauli ∘ J, (pauli_parent _ _).mpr hJ⟩

end QubitSettings.Companion
