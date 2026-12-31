import QubitMeasurements.Seven.CensusWalkEndpoint

/-!
# Extending the cube classification to every maximizer

At fixed column lengths the squared distance of the frame operator from
(5/27)I differs from the Gram energy by a constant. A maximizer of this
distance among optimizers therefore has an extreme Gram matrix. If the
extreme optimizers belong to the cube orbit, the maximum distance is zero,
so every optimizer is itself a maximizer of the distance.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.ContactRank

local notation "Cols" => Fin 7 → EuclideanSpace ℝ (Fin 3)

/-- Squared Frobenius distance of the frame operator from the witness frame. -/
noncomputable def frameDefect (x : Cols) : ℝ :=
  gramEnergy x - 2 * (5 / 27) * (∑ i, ‖x i‖ ^ 2) + 3 * (5 / 27 : ℝ) ^ 2

private noncomputable def frameEntry (x : Cols) (a b : Fin 3) : ℝ :=
  ∑ i, x i a * x i b

private lemma frameEntry_trace (x : Cols) :
    (∑ a, frameEntry x a a) = ∑ i, ‖x i‖ ^ 2 := by
  simp only [frameEntry, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Real.inner_apply]
  rw [Finset.sum_comm]

private lemma frameEntry_energy (x : Cols) :
    gramEnergy x = ∑ a, ∑ b, frameEntry x a b ^ 2 := by
  simp only [gramEnergy, frameEntry, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
    sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma frameDefect_expansion (x : Cols) :
    frameDefect x = ∑ a, ∑ b, (frameEntry x a b - (if a = b then 5 / 27 else 0)) ^ 2 := by
  rw [frameDefect, frameEntry_energy, ← frameEntry_trace]
  simp [Fin.sum_univ_three]
  ring

theorem frameDefect_nonneg (x : Cols) : 0 ≤ frameDefect x := by
  rw [frameDefect_expansion]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma witness_frameEntry (a b : Fin 3) :
    frameEntry witness a b = if a = b then (5 : ℝ) / 27 else 0 := by
  have hi : ∀ u v : Fin 3, (∑ i, cube i u * cube i v) = if u = v then (5 : ℤ) else 0 := by
    decide +kernel
  have hc : (∑ i, (cube i a : ℝ) * (cube i b : ℝ)) = if a = b then (5 : ℝ) else 0 := by
    exact_mod_cast hi a b
  calc
    _ = (√(27 : ℝ))⁻¹ ^ 2 * (∑ i, (cube i a : ℝ) * (cube i b : ℝ)) := by
      rw [Finset.mul_sum]
      unfold frameEntry
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((√(27 : ℝ))⁻¹ * (cube i a : ℝ)) * ((√(27 : ℝ))⁻¹ * (cube i b : ℝ)) = _
      ring
    _ = _ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27), hc]
      split <;> norm_num

theorem frameDefect_witness : frameDefect witness = 0 := by
  rw [frameDefect_expansion]
  simp [witness_frameEntry]

/-- The defect ignores permutations, independent outcome swaps and common isometries. -/
theorem frameDefect_related {x y : Cols} (h : Related x y) :
    frameDefect x = frameDefect y := by
  obtain ⟨O, σ, d, hd⟩ := h
  have hsq (i j : Fin 7) :
      ⟪x i, x j⟫ ^ 2 = ⟪y (σ i), y (σ j)⟫ ^ 2 := by
    rw [← O.inner_map_map (x i) (x j), hd, hd]
    rcases Int.units_eq_one_or (d i) with hi | hi <;>
      rcases Int.units_eq_one_or (d j) with hj | hj <;>
        simp [hi, hj, Units.smul_def]
  have hn (i : Fin 7) : ‖x i‖ = ‖y (σ i)‖ := by
    rw [← O.norm_map (x i), hd, norm_units_zsmul]
  have he : gramEnergy x = gramEnergy y := by
    unfold gramEnergy
    simp_rw [hsq]
    rw [← Equiv.sum_comp σ (fun i => ∑ j, ⟪y i, y j⟫ ^ 2)]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => ⟪y (σ i), y j⟫ ^ 2)
  have ht : (∑ i, ‖x i‖ ^ 2) = ∑ i, ‖y i‖ ^ 2 := by
    simp_rw [hn]
    exact Equiv.sum_comp σ (fun i => ‖y i‖ ^ 2)
  rw [frameDefect, frameDefect, he, ht]

private lemma extreme_of_maxDefect {x : Cols} (hl : normSum x = R 7)
    (he : ∀ y : Cols, maxSignedSum y ≤ 1 → normSum y = R 7 → frameDefect y ≤ frameDefect x) :
    ExtremeGram x := by
  intro y z hy hz hyl hzl hmid
  have bound (u : Cols) (hu : maxSignedSum u ≤ 1) (hu' : ∀ k, ‖u k‖ = ‖x k‖) :
      gramEnergy u ≤ gramEnergy x := by
    have hs := he u hu (by rw [← hl]; simp only [normSum, hu'])
    simp only [frameDefect, hu'] at hs
    linarith only [hs]
  exact eq_of_gramEnergy (bound y hy hyl) (bound z hz hzl) hmid

/-- Classification of all extreme optimizers suffices for every optimizer. -/
theorem extreme_of_cube
    (h : ∀ x : Cols, maxSignedSum x ≤ 1 → normSum x = R 7 → ExtremeGram x → Rotated x witness)
    (x : Cols) (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) : ExtremeGram x := by
  let K : Set Cols := {z | maxSignedSum z ≤ 1 ∧ normSum z = R 7}
  have hcap : IsClosed {z : Cols | maxSignedSum z ≤ 1} := by
    simp_rw [maxSignedSum_le_iff]
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun ε => isClosed_le ?_ continuous_const
    refine continuous_norm.comp (continuous_finsetSum _ fun i _ => ?_)
    simp only [Units.smul_def]
    exact (continuous_apply i).zsmul _
  have ht : Continuous (fun z : Cols => normSum z) := by unfold normSum; fun_prop
  have hcl : IsClosed K := hcap.inter (isClosed_eq ht continuous_const)
  have hsub : K ⊆ Metric.closedBall 0 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact norm_le_of_feasible (maxSignedSum_le_iff.mp hz.1)
  have hc : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
  have hn : K.Nonempty := ⟨x, hf, hl⟩
  have he : ContinuousOn frameDefect K := by unfold frameDefect gramEnergy; fun_prop
  obtain ⟨y, ⟨hy, hyl⟩, hmax⟩ := hc.exists_isMaxOn hn he
  have maximal (z : Cols) (hz : maxSignedSum z ≤ 1) (hzl : normSum z = R 7) :
      frameDefect z ≤ frameDefect y := hmax ⟨hz, hzl⟩
  have hrot := h y hy hyl (extreme_of_maxDefect hyl maximal)
  have hw : frameDefect y = 0 :=
    (frameDefect_related (related_iff_rotated.mpr hrot)).trans frameDefect_witness
  exact extreme_of_maxDefect hl fun z hz hzl =>
    (maximal z hz hzl).trans (hw.trans_le (frameDefect_nonneg x))

end QubitSettings.Seven.Census.ContactRank
