import QubitMeasurements.Seven.TenMotion

/-!
# Opposite velocities with the same acceleration

As in ActiveRankVariation, use cap perturbations x + t y + (t²/2) z.
Here individual lengths can change to first order. Factor the
symmetric difference of the two norms before passing to the limit.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Tangent

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Thirteen.A4 (row)
open ContactRank (contacts)

noncomputable def columnPath (x y z : V) (t : ℝ) : V :=
  x + t • y + (t ^ 2 / 2) • z

noncomputable def remainderSq (x y z : V) (t : ℝ) : ℝ :=
  ‖y‖ ^ 2 + ⟪x, z⟫ + t * ⟪y, z⟫ + t ^ 2 / 4 * ‖z‖ ^ 2

lemma columnPath_sq (x y z : V) (t : ℝ) :
    ‖columnPath x y z t‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, y⟫ + t ^ 2 * remainderSq x y z t := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [columnPath, remainderSq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, real_inner_comm x y, real_inner_comm x z,
    real_inner_comm y z]
  ring

lemma cap_eventually (x y z : V) (hf : ‖x‖ ≤ 1)
    (hc : ‖x‖ = 1 → ⟪x, y⟫ ≤ 0) (hs : ‖x‖ = 1 → ‖y‖ ^ 2 + ⟪x, z⟫ < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖columnPath x y z t‖ ≤ 1 := by
  rcases hf.lt_or_eq with h | h
  · have hp : Continuous (fun t => ‖columnPath x y z t‖) := by unfold columnPath; fun_prop
    have h₀ : ‖columnPath x y z 0‖ < 1 := by simpa [columnPath] using h
    exact ((hp.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const h₀
  · have hr : Continuous (remainderSq x y z) := by unfold remainderSq; fun_prop
    have h₀ : remainderSq x y z 0 < 0 := by simpa [remainderSq] using hs h
    have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), remainderSq x y z t ≤ 0 :=
      ((hr.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const h₀
    filter_upwards [he, self_mem_nhdsWithin] with t ht ht₀
    change 0 < t at ht₀
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [columnPath_sq, h]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * t by positivity) (hc h),
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) ht]

lemma columnPath_sum (x y z : Fin 7 → V) (t : ℝ) (ε : Fin 7 → ℤˣ) :
    ∑ i, ε i • columnPath (x i) (y i) (z i) t =
      columnPath (∑ i, ε i • x i) (∑ i, ε i • y i) (∑ i, ε i • z i) t := by
  simp only [columnPath, Units.smul_def, smul_add, smul_comm (_ : ℤ) (_ : ℝ),
    Finset.sum_add_distrib, ← Finset.smul_sum]


noncomputable def rate (x y : V) := ⟪x,y⟫ / ‖x‖
noncomputable def cost (x y z : V) :=
  (‖y‖ ^ 2 + ⟪x,z⟫ - rate x y ^ 2) / ‖x‖
noncomputable def denom (x y z : V) (t : ℝ) :=
  ‖columnPath x y z t‖ + ‖x‖ + t * rate x y
noncomputable def term (x y z : V) (t : ℝ) :=
  2 * (remainderSq x y z t - rate x y ^ 2) / denom x y z t

theorem length_identity {x : V} (hx : x ≠ 0) (y z : V) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ 2 * term x y z t =
      2 * (‖columnPath x y z t‖ - ‖x‖ - t * rate x y) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp : Continuous (denom x y z) := by unfold denom columnPath; fun_prop
  have h₀ : 0 < denom x y z 0 := by simp [denom,columnPath]; positivity
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < denom x y z t :=
    ((hp.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt h₀
  filter_upwards [he] with t ht
  rw [term, ← mul_div_assoc,div_eq_iff ht.ne',denom]
  have hr : ‖x‖ * rate x y = ⟪x,y⟫ := by unfold rate; field_simp
  linear_combination -2 * columnPath_sq x y z t + 4 * t * hr

theorem length_limit {x : V} (hx : x ≠ 0) (y z : V) :
    Tendsto (term x y z) (𝓝[>] (0 : ℝ)) (𝓝 (cost x y z)) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp : 0 < denom x y z 0 := by simp [denom,columnPath]; positivity
  have h : ContinuousAt (term x y z) 0 := by
    unfold term
    refine ContinuousAt.div ?_ ?_ hp.ne'
    · unfold remainderSq; fun_prop
    · unfold denom columnPath; fun_prop
  have h₀ : term x y z 0 = cost x y z := by
    simp [term, denom, remainderSq, columnPath, cost, ← two_mul]
    field_simp
  rw [← h₀]
  exact h.tendsto.mono_left nhdsWithin_le_nhds

variable {x : Fin 7 → V}

theorem average (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (y z : Fin 7 → V)
    (active : ∀ t ∈ contacts x,
      ⟪row x t,row y t⟫ = 0 ∧ ‖row y t‖^2 + ⟪row x t,row z t⟫ < 0) :
    (∑ i, cost (x i) (y i) (z i)) ≤ 0 := by
  have hn := nonzero_of_optimal hf hl
  have cap (b : Fin 7 → V) (hb : b = y ∨ b = -y) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (∑ i, term (x i) (b i) (z i) t) * t^2 ≤
        -2 * t * ∑ i, rate (x i) (b i) := by
    have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s : Fin 7 → ℤˣ,
        ‖∑ i, s i • columnPath (x i) (b i) (z i) t‖ ≤ 1 := by
      apply eventually_all.mpr
      intro s
      simp only [columnPath_sum]
      have H (h : ‖∑ i, s i • x i‖ = 1) :
          ⟪∑ i, s i • x i, ∑ i, s i • b i⟫ ≤ 0 ∧
          ‖∑ i, s i • b i‖ ^ 2 + ⟪∑ i, s i • x i, ∑ i, s i • z i⟫ < 0 := by
        have ht : Transport.encode s ∈ contacts x := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
          change ‖row x (Transport.encode s)‖ = 1
          rw [Motion.row_sum,norm_units_zsmul,h]
        have ha := active _ ht
        rw [Motion.row_sum,Motion.row_sum,Motion.row_sum,norm_units_zsmul] at ha
        have h' : ⟪∑ i, s i • x i, ∑ i, s i • y i⟫ = 0 ∧
            ‖∑ i, s i • y i‖ ^ 2 + ⟪∑ i, s i • x i, ∑ i, s i • z i⟫ < 0 := by
          rcases Int.units_eq_one_or ((s 0)⁻¹) with h' | h' <;>
            rw [h'] at ha <;> simpa [Units.smul_def] using ha
        rcases hb with rfl | rfl
        · exact ⟨h'.1.le,h'.2⟩
        · simpa [Finset.sum_neg_distrib,h'.1] using h'.2
      exact cap_eventually _ _ _ (maxSignedSum_le_iff.mp hf s) (fun h => (H h).1)
        (fun h => (H h).2)
    filter_upwards [he,eventually_all.mpr (fun i => length_identity (hn i) (b i) (z i))] with t ht hi
    have hm : (∑ i, ‖columnPath (x i) (b i) (z i) t‖) ≤ ∑ i, ‖x i‖ := by
      change normSum (fun i => columnPath (x i) (b i) (z i) t) ≤ normSum x
      rw [hl]
      exact (isGreatest_R 7).2 ⟨_,maxSignedSum_le_iff.mpr ht,rfl⟩
    rw [mul_comm,Finset.mul_sum]
    simp_rw [hi]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [hm]
  have hm := (tendsto_finsetSum Finset.univ (fun i _ => length_limit (hn i) (y i) (z i))).add
    (tendsto_finsetSum Finset.univ (fun i _ => length_limit (hn i) ((-y) i) (z i)))
  have hc : (∑ i, cost (x i) (y i) (z i)) + (∑ i, cost (x i) ((-y) i) (z i)) ≤ 0 := by
    refine le_of_tendsto hm ?_
    filter_upwards [cap y (.inl rfl),cap (-y) (.inr rfl),self_mem_nhdsWithin] with t hp hq ht
    change 0 < t at ht
    apply nonpos_of_mul_nonpos_left _ (sq_pos_of_pos ht)
    simp only [Pi.neg_apply, rate,inner_neg_right,neg_div,Finset.sum_neg_distrib] at hq hp
    rw [add_mul]
    exact le_trans (add_le_add hp hq) (le_of_eq (by ring))
  simp only [Pi.neg_apply,cost,rate,inner_neg_right,neg_div,neg_sq,norm_neg] at hc
  unfold cost rate
  linarith only [hc]

end QubitSettings.Seven.Census.Deletion.Ten.Tangent
