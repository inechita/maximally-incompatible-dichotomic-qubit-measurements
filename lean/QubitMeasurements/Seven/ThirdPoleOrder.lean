import QubitMeasurements.Seven.ThirdPoleSlide

/-! The two equal flips of the second column and the strict flip of the first force the length order at a maximizer. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

theorem adjacent16 (x : Fin 7 → V3) :
    row x 0 - x 2 - x 2 = row x 16 := by
  have h : Slack.word 0 = ![1,1,1,1,1,1,1] := by decide +kernel
  have k : Slack.word 16 = ![1,1,-1,1,1,1,1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem adjacent2 (x : Fin 7 → V3) :
    row x 0 - x 5 - x 5 = row x 2 := by
  have h : Slack.word 0 = ![1,1,1,1,1,1,1] := by decide +kernel
  have k : Slack.word 2 = ![1,1,1,1,1,-1,1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem adjacent60 (x : Fin 7 → V3) :
    row x 44 - x 2 - x 2 = row x 60 := by
  have h : Slack.word 44 = ![1,-1,1,-1,-1,1,1] := by decide +kernel
  have k : Slack.word 60 = ![1,-1,-1,-1,-1,1,1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem adjacent46 (x : Fin 7 → V3) :
    row x 44 - x 5 - x 5 = row x 46 := by
  have h : Slack.word 44 = ![1,-1,1,-1,-1,1,1] := by decide +kernel
  have k : Slack.word 46 = ![1,-1,1,-1,-1,-1,1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem adjacent47 (x : Fin 7 → V3) :
    -row x 63 - x 2 - x 2 = -row x 47 := by
  have h : Slack.word 63 = ![1,-1,-1,-1,-1,-1,-1] := by decide +kernel
  have k : Slack.word 47 = ![1,-1,1,-1,-1,-1,-1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem adjacent61 (x : Fin 7 → V3) :
    -row x 63 - x 5 - x 5 = -row x 61 := by
  have h : Slack.word 63 = ![1,-1,-1,-1,-1,-1,-1] := by decide +kernel
  have k : Slack.word 61 = ![1,-1,-1,-1,-1,1,-1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem flip_eq25 {v a : V3} (hv : ‖v‖^2 = 1) (ha : ‖v-a-a‖^2 = 1) :
    inner ℝ v a = ‖a‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq] at ha
  linarith only [ha,hv]

theorem Input.faces25 (h : Input x) :
    (‖x 2‖^2 < inner ℝ (row x 0) (x 2) ∧ inner ℝ (row x 0) (x 5) = ‖x 5‖^2) ∧
    (inner ℝ (row x 44) (x 2) = ‖x 2‖^2 ∧ inner ℝ (row x 44) (x 5) = ‖x 5‖^2) ∧
    (inner ℝ (-row x 63) (x 2) = ‖x 2‖^2 ∧ inner ℝ (-row x 63) (x 5) = ‖x 5‖^2) := by
  have ha := h.hit (q := 0) (by decide +kernel)
  have hb := h.hit (q := 44) (by decide +kernel)
  have hc : ‖-row x 63‖^2 = 1 := by rw [norm_neg]; exact h.hit (by decide +kernel)
  refine ⟨⟨SharedAxis.flip_strict ha ?_,flip_eq25 ha ?_⟩,⟨flip_eq25 hb ?_,flip_eq25 hb ?_⟩,
    flip_eq25 hc ?_,flip_eq25 hc ?_⟩
  · rw [adjacent16]; exact h.miss (by decide +kernel)
  · rw [adjacent2]; exact h.hit (by decide +kernel)
  · rw [adjacent60]; exact h.hit (by decide +kernel)
  · rw [adjacent46]; exact h.hit (by decide +kernel)
  · rw [adjacent47,norm_neg]; exact h.hit (by decide +kernel)
  · rw [adjacent61,norm_neg]; exact h.hit (by decide +kernel)

theorem Input.two_pos (h : Input x) : 0 < ‖x 2‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have h0 := h.faces25.1.1
  simp [hz] at h0

theorem Expansion.order25 {w : Fin 11 → ℝ} (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 2‖ ≤ ‖x 5‖ := by
  obtain ⟨u,hu⟩ := directions_exist x
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := h.toInput.faces25
  have hj := h.toInput.two_pos
  have hf : 0 < ‖x 5‖ := lt_of_le_of_ne (norm_nonneg _) fun he => by
    have hp := h.fifth
    rw [← he] at hp
    norm_num at hp
  have val (r : V3) (ha : ‖x 2‖^2 ≤ inner ℝ r (x 2))
      (hb : inner ℝ r (x 5) = ‖x 5‖^2) :
      ‖x 2‖ ≤ inner ℝ r (u 2) ∧ inner ℝ r (u 5) = ‖x 5‖ := by
    constructor
    · apply le_of_mul_le_mul_left _ hj
      rw [← sq,← real_inner_smul_right,← hu.along 2]
      exact ha
    · apply mul_left_cancel₀ hf.ne'
      rw [← real_inner_smul_right,← hu.along 5,hb,sq]
  obtain ⟨a',b'⟩ := val _ a.le b
  obtain ⟨c',d'⟩ := val _ c.ge d
  obtain ⟨e',f'⟩ := val _ e.ge f
  have hn : u 2 + u 5 ≠ 0 := by
    intro hz
    have hp : 0 < inner ℝ (row x 0) (u 2 + u 5) := by
      rw [inner_add_right,b']
      exact add_pos (hj.trans_le a') hf
    rw [hz,inner_zero_right] at hp
    exact lt_irrefl _ hp
  by_contra! lt
  have hh := strict_test25 hu h.toInput ho hn (v := u 5 - u 2)
    (by rw [inner_sub_right,b']; exact sub_neg.mpr (lt.trans_le a'))
    (by rw [inner_sub_right,d']; exact sub_neg.mpr (lt.trans_le c'))
    (by rw [inner_sub_right,f']; exact sub_neg.mpr (lt.trans_le e'))
  rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,hu.unit,hu.unit,real_inner_comm (u 2) (u 5)] at hh
  exact (lt_irrefl _ (show (0:ℝ) < 0 by linarith only [hh]))

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
