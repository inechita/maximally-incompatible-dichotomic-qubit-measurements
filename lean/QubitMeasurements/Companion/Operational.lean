import QubitMeasurements.Companion.Matrix
import QubitMeasurements.Companion.Attainment
import QubitMeasurements.Companion.Sharpness

/-!
# The operational problem for complex two-dimensional POVMs

These statements quantify over all binary effects, using uniform noise on
both outcomes. One and the same positive matrix family gives all marginals.
-/

noncomputable section
open scoped ComplexOrder
open Finset
namespace QubitSettings.Companion
variable {g : ℕ} {w : Fin g → ℝ} {A : Fin g → M2}

/-- Measure at visibility ηwᵢ, for every coordinate on the natural ray. -/
def operational (w : Fin g → ℝ) (A : Fin g → M2) : Set ℝ :=
  {η | ray w η ∧ ∃ J : Sign g → M2, (∀ s, (J s).PosSemidef) ∧
    ∑ s, J s = 1 ∧ ∀ i r, (∑ s : Sign g with s i = r, J s) =
      (η * w i) • matrixEffect (A i) r + (1 - η * w i) • ((2 : ℝ)⁻¹ • (1 : M2))}

lemma matrix_noise (a : M2) (s : ℤˣ) (t : ℝ) :
    matrixEffect (t • a) s = t • matrixEffect a s +
      (1 - t) • ((2 : ℝ)⁻¹ • (1 : M2)) := by
  unfold matrixEffect
  module

theorem matrix_marginals (J : Sign g → M2) (A : Fin g → M2)
    (hp : ∀ s, (J s).PosSemidef) (hs : ∑ s, J s = 1) :
    MatrixParent J A ↔ ∀ i r, (∑ s : Sign g with s i = r, J s) = matrixEffect (A i) r := by
  constructor
  · intro h i r
    rw [sum_filter, matrixEffect, ← hs, ← h.2.2 i, smul_sum, ← sum_add_distrib, smul_sum]
    apply sum_congr rfl
    intro s _
    rcases Int.units_eq_one_or (s i) with he | he <;>
      rcases Int.units_eq_one_or r with rfl | rfl <;>
      norm_num [he, show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide] <;> module
  · intro h
    refine ⟨hp, hs, fun i => ?_⟩
    have hd : A i = matrixEffect (A i) 1 - matrixEffect (A i) (-1) := by
      simp only [matrixEffect, bit_neg, bit_one]
      module
    rw [hd, ← h, ← h, sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    rcases Int.units_eq_one_or (s i) with he | he <;>
      norm_num [he, show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide]

theorem operational_pauli (w : Fin g → ℝ) (a : Fin g → B) :
    operational w (pauli ∘ a) = visibilities w a := by
  ext η
  simp only [operational, Set.mem_ofPred_eq, visibilities, ← pauli_compatible]
  have he (i r) : matrixEffect ((pauli ∘ noisy w η a) i) r =
      (η * w i) • matrixEffect ((pauli ∘ a) i) r +
      (1 - η * w i) • ((2 : ℝ)⁻¹ • (1 : M2)) := by
    simp only [Function.comp_apply, noisy, map_smul, matrix_noise]
  refine and_congr_right fun _ => ?_
  simp_rw [← he]
  constructor
  · rintro ⟨J, hp, hs, hm⟩
    exact ⟨J, (matrix_marginals _ _ hp hs).mpr hm⟩
  · rintro ⟨J, h⟩
    exact ⟨J, h.1, h.2.1, (matrix_marginals _ _ h.1 h.2.1).mp h⟩

def threshold (w : Fin g → ℝ) (A : Fin g → M2) := sSup (operational w A)

def thresholds (w : Fin g → ℝ) : Set ℝ :=
  {r | ∃ A : Fin g → M2, (∀ i, MatrixBinary (A i)) ∧ threshold w A = r}

def gamma (w : Fin g → ℝ) := sInf (thresholds w)

lemma matrix_tuple (h : ∀ i, MatrixBinary (A i)) :
    ∃ a : Fin g → B, (∀ i, Binary (a i)) ∧ A = pauli ∘ a := by
  choose a ha he using fun i => (h i).exists_pauli
  exact ⟨a, ha, funext fun i => (he i).symm⟩

theorem threshold_max (hg : 0 < g) (hw : ∀ i, 0 < w i) (ha : ∀ i, MatrixBinary (A i)) :
    IsGreatest (operational w A) (threshold w A) := by
  obtain ⟨a,h,rfl⟩ := matrix_tuple ha
  rw [threshold, operational_pauli]
  exact visibility_max hg hw h

theorem sharp_score (hg : 0 < g) (hw : ∀ i, 0 < w i) {u : Fin g → V}
    (hu : ∀ i, ‖u i‖ = 1) : threshold w (pauli ∘ sharp u) = (support w u)⁻¹ := by
  rw [threshold, operational_pauli]
  exact (sharp_threshold hg hw hu).csSup_eq

/-- The infimum over all binary qubit measurements is attained. -/
theorem threshold_min (hg : 0 < g) (hw : ∀ i, 0 < w i) :
    IsLeast (thresholds w) (radius w)⁻¹ := by
  obtain ⟨a,ha,hx⟩ := worst_attained hg hw
  refine ⟨⟨pauli ∘ a, fun i => (pauli_binary _).mpr (ha i), ?_⟩, ?_⟩
  · rw [threshold, operational_pauli]
    exact hx.csSup_eq
  · rintro t ⟨A,hA,rfl⟩
    apply (threshold_max hg hw hA).2
    obtain ⟨b,hb,rfl⟩ := matrix_tuple hA
    rw [operational_pauli]
    exact universal hg hw hb

theorem gamma_eq (hg : 0 < g) (hw : ∀ i, 0 < w i) :
    gamma w = (radius w)⁻¹ := (threshold_min hg hw).csInf_eq

theorem gamma_one (hg : 0 < g) : gamma (1 : Fin g → ℝ) = (R g)⁻¹ := by
  rw [gamma_eq hg (by intro; exact zero_lt_one), radius_one]

theorem matrix_sharpness (hg : 2 ≤ g) (hw : ∀ i, 0 < w i) (hs : FullSupport w)
    (ha : ∀ i, MatrixBinary (A i)) :
    threshold w A = gamma w ↔
      ∃ x ∈ cap g, lengthW w x = radius w ∧ A = pauli ∘ sharp (dir ∘ x) := by
  have hg' : 0 < g := by omega
  obtain ⟨a,h,rfl⟩ := matrix_tuple ha
  rw [gamma_eq hg' hw, threshold, operational_pauli]
  have eq : sSup (visibilities w a) = (radius w)⁻¹ ↔
      IsGreatest (visibilities w a) (radius w)⁻¹ :=
    ⟨fun he => he ▸ visibility_max hg' hw h, IsGreatest.csSup_eq⟩
  rw [eq, sharpness hg hw hs h]
  simp only [funext_iff, Function.comp_apply, pauli_injective.eq_iff]

end QubitSettings.Companion
