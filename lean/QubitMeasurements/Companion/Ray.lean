import QubitMeasurements.Companion.Parent
import QubitMeasurements.Companion.Channel
import QubitMeasurements.Companion.Polar
import QubitMeasurements.Companion.Weighted

/-!
# Visibility along a natural ray

Maley, Proposition 2.1. The parameter is not clipped at one.
We retain the coordinate constraints η wᵢ ≤ 1 separately.
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace QubitSettings.Companion
variable {g : ℕ}

variable {w : Fin g → ℝ} {u : Fin g → V} {A : Fin g → B} {η : ℝ}

theorem unbiased_iff (w : Fin g → ℝ) (u : Fin g → V) (he : 0 ≤ η) :
    Compatible (noisy w η (sharp u)) ↔ η * support w u ≤ 1 := by
  have eq : noisy w η (sharp u) = sharp (fun i => (η * w i) • u i) := by
    funext i
    simp [noisy, sharp, Prod.smul_mk]
  rw [eq, compatible_sharp_iff, polar_iff]
  have pair (x : Fin g → V) :
      pairing (fun i => (η * w i) • u i) x = η * score w u x := by
    simp only [pairing, score, real_inner_smul_left, mul_sum, mul_assoc]
  simp_rw [pair]
  constructor
  · intro h
    obtain ⟨x,hx,hx'⟩ := (support_max w u).1
    rw [← hx']
    exact h x hx
  · intro h x hx
    exact (mul_le_mul_of_nonneg_left ((support_max w u).2 ⟨x,hx,rfl⟩) he).trans h

lemma ray_inv {r : ℝ} (hr : 0 < r) (h : ∀ i, w i ≤ r) : ray w r⁻¹ :=
  ⟨(inv_pos.mpr hr).le, fun i => by rw [inv_mul_le_iff₀ hr, mul_one]; exact h i⟩

theorem sharp_threshold (hg : 0 < g) (hw : ∀ i, 0 < w i) (hu : ∀ i, ‖u i‖ = 1) :
    IsGreatest (visibilities w (sharp u)) (support w u)⁻¹ := by
  have hw' := weight_le_support w hu
  have hp := (hw ⟨0,hg⟩).trans_le (hw' _)
  have hr := ray_inv hp hw'
  refine ⟨⟨hr, (unbiased_iff w u hr.1).mpr (inv_mul_cancel₀ hp.ne').le⟩, ?_⟩
  rintro η ⟨he,hc⟩
  rw [← one_div, le_div_iff₀ hp]
  exact (unbiased_iff w u he.1).mp hc

/-- Retain a proportion r of each sharp or unsharp observable, adding
a conditional bias to the outputs of one common parent. -/
lemma realize (w : Fin g → ℝ) (η : ℝ) (r : Fin g → ℝ)
    (hr : ∀ i, |η * w i * (A i).1| + |r i| ≤ 1)
    (hu : ∀ i, r i • u i = (A i).2) (hc : Compatible (noisy w η (sharp u))) :
    Compatible (noisy w η A) := by
  obtain ⟨J,hJ⟩ := hc
  have ht := hJ.output _ _ hr
  have h (i : Fin g) :
      (η * w i * (A i).1) • ident + r i • noisy w η (sharp u) i = noisy w η A i := by
    apply Prod.ext
    · simp [ident, noisy, sharp]
    · simp only [ident, noisy, sharp, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
      rw [smul_comm, hu]
  exact ⟨_, (funext h) ▸ ht⟩

lemma dir_scale (v : V) : ‖v‖ • dir v = v := by
  by_cases hv : v = 0
  · simp [hv]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v

lemma dir_bound (v : V) : ‖dir v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv, dir]
  exact (dir_unit hv).le

/-- Existence at the universal endpoint, quantifying over biased effects. -/
theorem universal (hg : 0 < g) (hw : ∀ i, 0 < w i) (ha : ∀ i, Binary (A i)) :
    (radius w)⁻¹ ∈ visibilities w A := by
  have hp := radius_pos hg hw
  have hr := ray_inv hp (weight_le w)
  refine ⟨hr, realize w _ (fun i => ‖(A i).2‖) (u := fun i => dir (A i).2) ?_
    (fun i => dir_scale _) ?_⟩
  · intro i
    rw [abs_norm, abs_mul, abs_of_nonneg (mul_nonneg hr.1 (hw i).le)]
    exact (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) (hr.2 i)) _).trans (ha i)
  · rw [unbiased_iff _ _ hr.1, inv_mul_le_iff₀ hp, mul_one]
    exact support_le hw (fun i => dir_bound _)

lemma maximizing_sharp (hg : 0 < g) (hw : ∀ i, 0 < w i) (hu : ∀ i, ‖u i‖ = 1)
    {x : Fin g → V} (hx : x ∈ cap g) (hl : lengthW w x = radius w)
    (he : ∀ i, x i ≠ 0 → u i = dir (x i)) :
    IsGreatest (visibilities w (sharp u)) (radius w)⁻¹ := by
  have hs : support w u = radius w := by
    refine le_antisymm (support_le hw fun i => (hu i).le) ((support_max w u).2 ⟨x,hx,?_⟩)
    rw [← hl]
    apply sum_congr rfl
    intro i _
    by_cases hi : x i = 0
    · simp [hi]
    rw [he i hi, dir_inner]
  rw [← hs]
  exact sharp_threshold hg hw hu

theorem worst_attained (hg : 0 < g) (hw : ∀ i, 0 < w i) :
    ∃ A : Fin g → B, (∀ i, Binary (A i)) ∧
      IsGreatest (visibilities w A) (radius w)⁻¹ := by
  obtain ⟨x,hx,hl⟩ := (radius_max w).1
  let u := fun i => if x i = 0 then north else dir (x i)
  have hu (i) : ‖u i‖ = 1 := by
    dsimp [u]
    split
    · exact north_unit
    · exact dir_unit (by assumption)
  refine ⟨sharp u, fun i => by simp [Binary, sharp, hu],
    maximizing_sharp hg hw hu hx hl ?_⟩
  intro i hi
  simp [u, hi]

end QubitSettings.Companion
