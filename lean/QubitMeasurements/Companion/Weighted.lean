import QubitMeasurements.Companion.Defs

/-!
# Attainment and the two weighted support functions

The cap is the one in QubitSettings.Basic. The weighted length maximum is
Maley (2.1) and the support in a prescribed direction is (2.2).
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace QubitSettings.Companion
variable {g : ℕ}


def cap (g : ℕ) : Set (Fin g → V) := {x | maxSignedSum x ≤ 1}
def lengthW (w : Fin g → ℝ) (x : Fin g → V) := ∑ i, w i * ‖x i‖
def score (w : Fin g → ℝ) (u x : Fin g → V) := ∑ i, w i * ⟪u i, x i⟫
def radius (w : Fin g → ℝ) := sSup (lengthW w '' cap g)
def support (w : Fin g → ℝ) (u : Fin g → V) := sSup (score w u '' cap g)

lemma cap_compact (g : ℕ) : IsCompact (cap g) := by
  have hc : IsClosed (cap g) := by
    simp only [cap, maxSignedSum_le_iff, Set.ofPred_forall]
    refine isClosed_iInter fun ε => isClosed_le ?_ continuous_const
    exact continuous_norm.comp (continuous_finsetSum _ fun i _ => by
      simp only [Units.smul_def]
      exact (continuous_apply i).zsmul _)
  apply (isCompact_closedBall (0 : Fin g → V) 1).of_isClosed_subset hc
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact norm_le_of_feasible (maxSignedSum_le_iff.mp hx)

theorem radius_max (w : Fin g → ℝ) : IsGreatest (lengthW w '' cap g) (radius w) := by
  have h : Continuous (lengthW w) := by unfold lengthW; fun_prop
  exact ((cap_compact g).image h).isGreatest_sSup
    (Set.Nonempty.image _ ⟨0, maxSignedSum_le_iff.mpr (by simp)⟩)

theorem support_max (w : Fin g → ℝ) (u : Fin g → V) :
    IsGreatest (score w u '' cap g) (support w u) := by
  have h : Continuous (score w u) := by unfold score; fun_prop
  exact ((cap_compact g).image h).isGreatest_sSup
    (Set.Nonempty.image _ ⟨0, maxSignedSum_le_iff.mpr (by simp)⟩)

lemma radius_one (g : ℕ) : radius (1 : Fin g → ℝ) = R g := by
  apply IsGreatest.unique (radius_max _)
  simpa [lengthW, cap, Set.image, normSum] using isGreatest_R g

def probe (i : Fin g) (v : V) (j : Fin g) : V := if i = j then v else 0

lemma probe_mem (i : Fin g) {v : V} (hv : ‖v‖ = 1) : probe i v ∈ cap g := by
  apply maxSignedSum_le_iff.mpr
  intro s
  rw [sum_eq_single i]
  · rcases Int.units_eq_one_or (s i) with h | h <;> simp [h, probe, hv]
  · intro j _ hj
    simp [probe, Ne.symm hj]
  · simp

def north : V := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
lemma north_unit : ‖north‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [north, Fin.sum_univ_succ]

lemma weight_le (w : Fin g → ℝ) (i : Fin g) : w i ≤ radius w := by
  apply (radius_max w).2
  refine ⟨probe i north, probe_mem i north_unit, ?_⟩
  unfold lengthW
  rw [sum_eq_single i]
  · simp [probe, north_unit]
  · intro j _ hj
    simp [probe, Ne.symm hj]
  · simp

lemma weight_le_support (w : Fin g → ℝ) {u : Fin g → V} (hu : ∀ i, ‖u i‖ = 1)
    (i : Fin g) : w i ≤ support w u := by
  apply (support_max w u).2
  refine ⟨probe i (u i), probe_mem i (hu i), ?_⟩
  unfold score
  rw [sum_eq_single i]
  · simp [probe, hu]
  · intro j _ hj
    simp [probe, Ne.symm hj]
  · simp

variable {w : Fin g → ℝ} {u x : Fin g → V}

lemma radius_pos (hg : 0 < g) (hw : ∀ i, 0 < w i) : 0 < radius w :=
  lt_of_lt_of_le (hw ⟨0,hg⟩) (weight_le w _)

lemma score_le (hw : ∀ i, 0 < w i) (hu : ∀ i, ‖u i‖ ≤ 1) (x : Fin g → V) :
    score w u x ≤ lengthW w x := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hu i))

lemma support_le (hw : ∀ i, 0 < w i) (hu : ∀ i, ‖u i‖ ≤ 1) :
    support w u ≤ radius w := by
  obtain ⟨x,hx,he⟩ := (support_max w u).1
  exact he.symm.trans_le ((score_le hw hu x).trans ((radius_max w).2 ⟨x,hx,rfl⟩))

lemma dir_unit {v : V} (h : v ≠ 0) : ‖dir v‖ = 1 := by
  rw [dir, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma dir_inner (v : V) : ⟪dir v, v⟫ = ‖v‖ := by
  by_cases h : v = 0
  · simp [h]
  rw [dir, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀
    (norm_ne_zero_iff.mpr h)]

lemma score_dir (w : Fin g → ℝ) (x : Fin g → V) : score w (dir ∘ x) x = lengthW w x := by
  simp [score, lengthW, dir_inner]

/-- Rigidity only concerns nonzero columns. -/
lemma score_eq (hw : ∀ i, 0 < w i) (hu : ∀ i, ‖u i‖ ≤ 1)
    (he : score w u x = lengthW w x) (i : Fin g) (hi : x i ≠ 0) : u i = dir (x i) := by
  have hle (j : Fin g) (_ : j ∈ univ) : w j * ⟪u j, x j⟫ ≤ w j * ‖x j‖ :=
    mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hu j))) (hw j).le
  have hh := (sum_eq_sum_iff_of_le hle).mp he i (mem_univ _)
  have hm := mul_left_cancel₀ (hw i).ne' hh
  have hu' := hu i
  have hinner : ⟪u i, dir (x i)⟫ = 1 := by
    rw [dir, real_inner_smul_right, hm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hs := norm_sub_sq_real (u i) (dir (x i))
  rw [dir_unit hi, hinner] at hs
  nlinarith [norm_nonneg (u i), norm_nonneg (u i - dir (x i))]

end QubitSettings.Companion
