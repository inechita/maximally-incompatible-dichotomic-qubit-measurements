import QubitMeasurements.Companion.Orbit
import QubitMeasurements.Companion.Projectors
import QubitMeasurements.Seven.CensusWalkEndpoint

/-!
# Seven binary effects with fair-coin noise

Maley, Theorem 1.1 and Proposition 2.1. Here the input is the positive
outcome E, and the other outcome is I − E. The general measurement
companion uses the observable E − (I − E). We prove the conversion, including
the marginal for the other outcome. The infimum ranges over all effects.
-/

noncomputable section
open scoped ComplexOrder
namespace QubitSettings.Seven.Physical
open Companion (M2 V Sign matrixEffect MatrixBinary operational pauli sharp dir)

abbrev Effects := Fin 7 → M2

def Valid (E : Effects) : Prop := ∀ i, (E i).PosSemidef ∧ (1 - E i).PosSemidef

def admitted (E : Effects) : Set ℝ :=
  {η | η ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ H : Sign 7 → M2, (∀ s, (H s).PosSemidef) ∧
    ∑ s, H s = 1 ∧ ∀ i, (∑ s : Sign 7 with s i = 1, H s) =
      η • E i + (1 - η) • ((2 : ℝ)⁻¹ • (1 : M2))}

def visibility (E : Effects) : ℝ := sSup (admitted E)

def gamma : ℝ := sInf {η : ℝ | ∃ E : Effects, Valid E ∧ visibility E = η}

def difference (E : Effects) : Effects := fun i => E i - (1 - E i)

def positive (A : Effects) : Effects := fun i => matrixEffect (A i) 1

def tests (u : Fin 7 → V) : Effects := positive (pauli ∘ sharp u)

theorem plus (E : Effects) (i : Fin 7) : matrixEffect (difference E i) 1 = E i := by
  simp only [matrixEffect, difference, Companion.bit_one, one_smul]
  module

theorem minus (E : Effects) (i : Fin 7) : matrixEffect (difference E i) (-1) = 1 - E i := by
  simp only [matrixEffect, difference, Companion.bit_neg, Companion.bit_one, neg_smul, one_smul]
  module

theorem difference_positive (A : Effects) : difference (positive A) = A := by
  funext i
  simp only [difference, positive, matrixEffect, Companion.bit_one, one_smul]
  module

theorem difference_eq (E A : Effects) : difference E = A ↔ E = positive A := by
  constructor
  · rintro rfl
    exact funext fun i => (plus E i).symm
  · rintro rfl
    exact difference_positive A

theorem valid_iff (E : Effects) : Valid E ↔ ∀ i, MatrixBinary (difference E i) := by
  constructor
  · intro h i
    exact (Companion.matrixBinary_iff_effects _).mpr
      ⟨E i,1 - E i,(h i).1,(h i).2,by abel,rfl⟩
  · intro h i
    exact ⟨(plus E i) ▸ h i 1, (minus E i) ▸ h i (-1)⟩

private theorem complement (H : Sign 7 → M2) (hs : ∑ s, H s = 1) (i : Fin 7) :
    (∑ s : Sign 7 with s i = -1, H s) = 1 - ∑ s : Sign 7 with s i = 1, H s := by
  rw [eq_sub_iff_add_eq, ← hs, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases Int.units_eq_one_or (s i) with he | he <;>
    norm_num [he, show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide]

theorem admitted_eq (E : Effects) : admitted E = operational 1 (difference E) := by
  ext η
  constructor
  · rintro ⟨⟨h0,h1⟩,H,hp,hs,hm⟩
    refine ⟨⟨h0,fun _ => by simpa using h1⟩,H,hp,hs,fun i s => ?_⟩
    simp only [Pi.one_apply, mul_one]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [plus,hm]
    · rw [minus,complement H hs,hm]
      module
  · rintro ⟨⟨h0,h1⟩,H,hp,hs,hm⟩
    refine ⟨⟨h0,by simpa using h1 0⟩,H,hp,hs,fun i => ?_⟩
    simpa only [Pi.one_apply,mul_one,plus] using hm i 1

theorem visibility_eq (E : Effects) :
    visibility E = Companion.threshold 1 (difference E) := by
  rw [visibility,admitted_eq,Companion.threshold]

theorem maximum {E : Effects} (h : Valid E) : IsGreatest (admitted E) (visibility E) := by
  rw [visibility_eq,admitted_eq]
  exact Companion.threshold_max (by decide) (fun _ => zero_lt_one) ((valid_iff E).mp h)

theorem gamma_eq : gamma = Companion.gamma (1 : Fin 7 → ℝ) := by
  unfold gamma Companion.gamma
  apply congrArg sInf
  ext η
  constructor
  · rintro ⟨E,h,rfl⟩
    exact ⟨difference E,(valid_iff E).mp h,(visibility_eq E).symm⟩
  · rintro ⟨A,h,rfl⟩
    refine ⟨positive A, (valid_iff _).mpr ?_, ?_⟩
    · rw [difference_positive]
      exact h
    · rw [visibility_eq,difference_positive]

/-- The exact reciprocal relation holds before the vector value is evaluated. -/
theorem reciprocal : gamma = (R 7)⁻¹ :=
  gamma_eq.trans (Companion.gamma_one (by decide))

theorem minimum : IsLeast {η : ℝ | ∃ E : Effects, Valid E ∧ visibility E = η} gamma := by
  have h := Companion.threshold_min (g := 7) (w := 1) (by decide) (fun _ => zero_lt_one)
  rw [Companion.radius_one] at h
  rw [reciprocal]
  obtain ⟨A,ha,ht⟩ := h.1
  constructor
  · refine ⟨positive A,(valid_iff _).mpr ?_,?_⟩
    · rwa [difference_positive]
    · rwa [visibility_eq,difference_positive]
  · rintro t ⟨E,hE,rfl⟩
    exact h.2 ⟨difference E,(valid_iff E).mp hE,(visibility_eq E).symm⟩

theorem worst (E : Effects) : (Valid E ∧ visibility E = gamma) ↔
    ∃ x : Fin 7 → V, maxSignedSum x ≤ 1 ∧ normSum x = R 7 ∧ E = tests (dir ∘ x) := by
  rw [valid_iff, visibility_eq, gamma_eq]
  change Companion.Worst (difference E) ↔ _
  rw [Companion.worst_iff (by decide)]
  simp only [difference_eq, tests]

/-- A biased or genuinely unsharp slot makes the visibility strictly larger.
Both effects of every worst slot must be trace-one orthogonal projectors. -/
theorem sharp_of_worst {E : Effects} (h : Valid E) (ht : visibility E = gamma)
    (i : Fin 7) (s : ℤˣ) :
    let P := matrixEffect (difference E i) s
    P.PosSemidef ∧ P.trace = 1 ∧ P * P = P := by
  obtain ⟨x,hc,hl,rfl⟩ := (worst E).mp ⟨h,ht⟩
  simp only [tests,difference_positive,Function.comp_apply,sharp]
  exact Companion.projectors (Companion.dir_unit (nonzero_of_optimal hc hl i)) s

theorem nonsharp_strict {E : Effects} (h : Valid E) (i : Fin 7)
    (hn : ¬ ((E i).trace = 1 ∧ E i * E i = E i)) : gamma < visibility E := by
  refine lt_of_le_of_ne (minimum.2 ⟨E,h,rfl⟩) fun eq => ?_
  have hh := (sharp_of_worst h eq.symm i 1).2
  rw [plus] at hh
  exact hn hh

end QubitSettings.Seven.Physical
