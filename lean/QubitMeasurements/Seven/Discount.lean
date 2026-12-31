import QubitMeasurements.Seven.Bloch
import QubitMeasurements.Seven.Deletion

/-!
# The strict comparison for a nonsharp slot

This is the analytic estimate of Proposition 2.1, before the conversion of a
support bound into compatible moments and the final binary postprocessing.
-/

open Filter Topology

namespace QubitSettings.Seven.Bloch

local notation "V" => EuclideanSpace ℝ (Fin 3)

noncomputable def factor (a : Fin 7 → ℝ) (r : Fin 7 → V) (η : ℝ) (i : Fin 7) :=
  ‖r i‖ / (1 - η * |a i|)

variable {a : Fin 7 → ℝ} {r : Fin 7 → V}

theorem denom_pos (he : Binary a r) {η : ℝ} (hη : 0 ≤ η) (hu : η < 1) (i : Fin 7) :
    0 < 1 - η * |a i| := by
  have h : |a i| ≤ 1 := by linarith [he i, norm_nonneg (r i)]
  exact sub_pos.mpr ((mul_le_of_le_one_right hη h).trans_lt hu)

theorem factor_bounds (he : Binary a r) {η : ℝ} (hη : 0 ≤ η) (hu : η < 1) (i : Fin 7) :
    0 ≤ factor a r η i ∧ factor a r η i ≤ 1 := by
  have hd := denom_pos he hη hu i
  unfold factor
  refine ⟨div_nonneg (norm_nonneg _) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  linarith [he i, mul_le_of_le_one_left (abs_nonneg (a i)) hu.le]

theorem factor_lt (he : Binary a r) {η : ℝ} (hη : 0 ≤ η) (hu : η < 1) (j : Fin 7)
    (hj : ¬ (a j = 0 ∧ ‖r j‖ = 1)) : factor a r η j < 1 := by
  rw [factor, div_lt_iff₀ (denom_pos he hη hu j)]
  by_cases hz : a j = 0
  · have h := he j
    have hn : ‖r j‖ ≠ 1 := fun e => hj ⟨hz, e⟩
    simp only [hz, abs_zero, zero_add, mul_zero, sub_zero, one_mul] at h ⊢
    exact lt_of_le_of_ne h hn
  · linarith [he j, mul_pos (sub_pos.mpr hu) (abs_pos.mpr hz)]

/-- A single nonsharp slot gives a strict support estimate for all capped
tuples at a common visibility strictly above the actual reciprocal radius. -/
theorem slack_of_gap (gap : R 6 < R 7) (he : Binary a r) (j : Fin 7)
    (hj : ¬ (a j = 0 ∧ ‖r j‖ = 1)) :
    ∃ η ∈ Set.Ioo (R 7)⁻¹ 1, ∀ x : Fin 7 → V, maxSignedSum x ≤ 1 →
      η * (∑ i, factor a r η i * ‖x i‖) < 1 := by
  let u := (R 7)⁻¹
  have hr : 1 < R 7 := lt_of_lt_of_le (by unfold benchmark; linarith [Real.sqrt_nonneg 3])
    benchmark_le_R
  have hp : 0 < R 7 := zero_lt_one.trans hr
  have hu : 0 < u := inv_pos.mpr hp
  have hu' : u < 1 := inv_lt_one_of_one_lt₀ hr
  let f := fun η => η * (factor a r η j * R 7 + (1 - factor a r η j) * R 6)
  have hc : ContinuousAt f u := by
    have hd := (denom_pos he hu.le hu' j).ne'
    unfold f factor
    fun_prop (disch := assumption)
  have hf : f u < 1 := by
    have hw := mul_pos (sub_pos.mpr (factor_lt he hu.le hu' j hj)) (sub_pos.mpr gap)
    have eq : u * R 7 = 1 := inv_mul_cancel₀ hp.ne'
    unfold f
    linarith only [eq, mul_pos hu hw]
  have hev : ∀ᶠ η in 𝓝[>] u, f η < 1 :=
    (hc.eventually (gt_mem_nhds hf)).filter_mono nhdsWithin_le_nhds
  have heu : ∀ᶠ η in 𝓝[>] u, η < 1 :=
    (gt_mem_nhds hu' : ∀ᶠ η in 𝓝 u, η < 1).filter_mono nhdsWithin_le_nhds
  have hel : ∀ᶠ η in 𝓝[>] u, u < η := self_mem_nhdsWithin
  obtain ⟨η, hl, hh, hfη⟩ := (hel.and (heu.and hev)).exists
  have hη := (hu.trans hl).le
  have ht := factor_bounds he hη hh
  refine ⟨η, ⟨hl, hh⟩, fun x hx => ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (weighted_deletion hx (fun i => (ht i).2) j (ht j).1) hη).trans_lt hfη

end QubitSettings.Seven.Bloch
