import QubitMeasurements.Seven.CrossPairExchange

/-! Flip costs on the actual unit sphere. The unchanged tight rows and all strict rows remain admissible. -/

namespace QubitSettings.Seven.Census.Thirteen.CrossPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


variable {u : Fin 7 → V3} {q : Fin 64} {L : Finset (Fin 64)} {i j : Fin 7}

theorem flip_unit (x : Fin 7 → V3) (q : Fin 64) (i : Fin 7) :
    ‖row x (Transport.encode (SixContacts.flip (Slack.word q) i))‖ =
      ‖row x q - Slack.word q i • x i - Slack.word q i • x i‖ := by
  simp only [row,Transport.word_encode,mul_smul,← Finset.smul_sum,norm_units_zsmul,
    SixContacts.change_sum,two_smul,sub_add_eq_sub_sub]

theorem unit_cost (hu : Directions x u) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x L) (hq : q ∈ L) (hi : 0 < ‖x i‖) :
    ‖x i‖ ≤ inner ℝ (row x q) (Slack.word q i • u i) := by
  have ht : ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((he q).mpr hq)).symm
  have hf : ‖row x (Transport.encode (SixContacts.flip (Slack.word q) i))‖^2 ≤ 1 := by
    have ht' := pow_le_pow_left₀ (norm_nonneg _)
      (maxSignedSum_le_iff.mp hc (Slack.word (Transport.encode (SixContacts.flip (Slack.word q) i)))) 2
    rw [one_pow] at ht'
    exact ht'
  rw [flip_unit,norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,
    norm_units_zsmul] at hf
  apply le_of_mul_le_mul_left _ hi
  rw [← real_inner_smul_right,← comm_unit,← hu.along i]
  linarith only [ht,hf]

theorem exact_cost (hu : Directions x u) (he : Transport.Exact x L) (hq : q ∈ L)
    (hj : 0 < ‖x j‖) (hh : Transport.encode (SixContacts.flip (Slack.word q) j) ∈ L) :
    inner ℝ (row x q) (Slack.word q j • u j) = ‖x j‖ := by
  have ht : ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((he q).mpr hq)).symm
  have hf : ‖row x (Transport.encode (SixContacts.flip (Slack.word q) j))‖^2 = 1 :=
    (sub_eq_zero.mp ((he _).mpr hh)).symm
  rw [flip_unit,norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,
    norm_units_zsmul] at hf
  apply mul_left_cancel₀ hj.ne'
  rw [← real_inner_smul_right,← comm_unit,← hu.along j]
  linarith only [ht,hf]

theorem pair_costs (hu : Directions x u) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x L) (hm : matched L i j) (hi : 0 < ‖x i‖) (hj : 0 < ‖x j‖)
    (hq : q ∈ L) (hs : Slack.word q j = -Slack.word q i) :
    ‖x i‖ ≤ inner ℝ (row x q) (Slack.word q i • u i) ∧
      inner ℝ (row x q) (Slack.word q i • u j) = -‖x j‖ := by
  refine ⟨unit_cost hu hc he hq hi,?_⟩
  rcases hm q hq with h | ⟨_,hf⟩
  · have hne : ∀ a : ℤˣ, a ≠ -a := by decide
    exact (hne _ (h.symm.trans hs)).elim
  have ht := exact_cost hu he hq hj hf
  have neg (a : ℤˣ) (y : V3) : (-a) • y = -(a • y) := by simp [Units.smul_def]
  rw [hs,neg,inner_neg_right] at ht
  exact neg_eq_iff_eq_neg.mp ht

end

end QubitSettings.Seven.Census.Thirteen.CrossPair
