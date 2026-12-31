import QubitMeasurements.Seven.SharedAxisMove

/-! The two affected contacts have tight flips on the axis and strict flips on the body. Only membership in the exact thirteen-word list is used. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

theorem Input.hit (h : Input x) {q : Fin 64} (hq : q ∈ local66) :
    ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((h.pattern q).mpr hq)).symm

theorem Input.miss (h : Input x) {q : Fin 64} (hq : q ∉ local66) :
    ‖row x q‖^2 < 1 := by
  have hy : ‖row x q‖ ≤ 1 := maxSignedSum_le_iff.mp h.cap (Slack.word q)
  have ht : ‖row x q‖^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hy 2
  exact lt_of_le_of_ne ht (fun he => hq ((h.pattern q).mp (sub_eq_zero.mpr he.symm)))

theorem flip_tie {v a : V3} (hv : ‖v‖^2 = 1) (ha : ‖-v+a+a‖^2 = 1) :
    inner ℝ v a = ‖a‖^2 := by
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,real_inner_self_eq_norm_sq,
    inner_neg_left,norm_neg] at ha
  linarith only [ha,hv]

theorem flip_strict {v a : V3} (hv : ‖v‖^2 = 1) (ha : ‖v-a-a‖^2 < 1) :
    ‖a‖^2 < inner ℝ v a := by
  rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,
    real_inner_self_eq_norm_sq] at ha
  linarith only [ha,hv]

theorem word63 (x : Fin 7 → V3) :
    row x 63 = -row x 0 + x 0 + x 0 := by
  have h : Slack.word 63 = ![1,-1,-1,-1,-1,-1,-1] := by decide +kernel
  have k : Slack.word 0 = ![1,1,1,1,1,1,1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem word39 (x : Fin 7 → V3) :
    row x 39 = -row x 24 + x 0 + x 0 := by
  have h : Slack.word 39 = ![1,-1,1,1,-1,-1,-1] := by decide +kernel
  have k : Slack.word 24 = ![1,1,-1,-1,1,1,1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem word32 (x : Fin 7 → V3) :
    row x 32 = row x 0 - x 1 - x 1 := by
  have h : Slack.word 32 = ![1,-1,1,1,1,1,1] := by decide +kernel
  have k : Slack.word 0 = ![1,1,1,1,1,1,1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem word56 (x : Fin 7 → V3) :
    row x 56 = row x 24 - x 1 - x 1 := by
  have h : Slack.word 56 = ![1,-1,-1,-1,1,1,1] := by decide +kernel
  have k : Slack.word 24 = ![1,1,-1,-1,1,1,1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem word29 (x : Fin 7 → V3) :
    row x 29 = -row x 34 + x 0 + x 0 := by
  have h : Slack.word 29 = ![1,1,-1,-1,-1,1,-1] := by decide +kernel
  have k : Slack.word 34 = ![1,-1,1,1,1,-1,1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem Input.projections (h : Input x) :
    inner ℝ (N x + D x) (x 0) = ‖x 0‖^2 ∧
    inner ℝ (N x - D x) (x 0) = ‖x 0‖^2 ∧
    ‖x 1‖^2 < inner ℝ (N x + D x) (x 1) ∧
    ‖x 1‖^2 < inner ℝ (N x - D x) (x 1) := by
  obtain ⟨hp,hm⟩ := poles h.pattern
  refine ⟨flip_tie hp ?_,flip_tie hm ?_,flip_strict hp ?_,flip_strict hm ?_⟩
  · rw [← north,← word63]
    exact h.hit (by decide +kernel)
  · rw [← south,← word39]
    exact h.hit (by decide +kernel)
  · rw [← north,← word32]
    exact h.miss (by decide +kernel)
  · rw [← south,← word56]
    exact h.miss (by decide +kernel)

theorem Input.positive (h : Input x) : 0 < ‖x 0‖ ∧ 0 < ‖x 1‖ := by
  constructor
  · apply norm_pos_iff.mpr
    intro he
    have hh := h.miss (q := 29) (by decide +kernel)
    rw [word29,he,add_zero,add_zero,norm_neg,h.hit (q := 34) (by decide +kernel)] at hh
    exact lt_irrefl _ hh
  · apply norm_pos_iff.mpr
    intro he
    have hh := h.projections.2.2.1
    rw [he,norm_zero,inner_zero_right] at hh
    norm_num at hh

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
