import QubitMeasurements.Seven.Transport

/-!
# Orientation at a tight sign word

The signed sum of a contact determines the orientation of every nonzero
column by comparison with the sign word obtained by flipping that column.
The weak inequality also holds at a zero column.
-/

namespace QubitSettings.Seven.Census.Parallel

local notation "V3" => EuclideanSpace ℝ (Fin 3)

noncomputable def probe (x : Fin 7 → V3) (t : Fin 64) : V3 :=
  ∑ j, Slack.word t j • x j

/-- A single flip in the unit cap gives a signed lower bound on each
projection. This uses only tightness of the indicated word. -/
theorem orient {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    {t : Fin 64} (ht : Slack.deficit x t = 0) (i : Fin 7) :
    ‖x i‖ ^ 2 ≤ ((Slack.word t i : ℤ) : ℝ) * inner ℝ (x i) (probe x t) := by
  let v := Slack.word t i • x i
  let ε : Fin 7 → ℤˣ := fun j => if j = i then -Slack.word t j else Slack.word t j
  have hs : probe x t - (∑ j, ε j • x j) = v + v := by
    rw [probe, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [v, ε, Units.smul_def]
    · intro j _ hj
      simp [ε, hj]
    · simp
  have hf : (∑ j, ε j • x j) = probe x t - (v + v) := by rw [← hs, sub_sub_cancel]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp hc ε) 2
  rw [hf, norm_sub_sq_real, norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_comm v (probe x t)] at hb
  change 1 - ‖probe x t‖ ^ 2 = 0 at ht
  have hn : ‖v‖ = ‖x i‖ := norm_units_zsmul _ _
  have h : ‖v‖ ^ 2 ≤ inner ℝ v (probe x t) := by linarith only [ht, hb]
  rw [hn, show v = ((Slack.word t i : ℤ) : ℝ) • x i from
    (Int.cast_smul_eq_zsmul ℝ _ _).symm, real_inner_smul_left] at h
  exact h

end QubitSettings.Seven.Census.Parallel
