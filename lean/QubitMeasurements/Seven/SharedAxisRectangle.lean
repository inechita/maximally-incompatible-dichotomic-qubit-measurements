import QubitMeasurements.Seven.SharedAxisLaws

/-! The four unchanged contacts 34, 35, 60, 61 form a signed rectangle. Its two orthogonality relations identify the exact cross terms in the two pole prices. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


def chord (x : Fin 7 → V3) := x 1 - x 0
def bridge (x : Fin 7 → V3) := D x + x 4 - x 5
def left (x : Fin 7 → V3) := inner ℝ (chord x) (x 4)
def right (x : Fin 7 → V3) := inner ℝ (chord x) (x 5)

theorem row34 (x : Fin 7 → V3) :
    row x 34 = -chord x + bridge x + x 6 := by
  have h : Slack.word 34 = ![1,-1,1,1,1,-1,1] := by decide +kernel
  rw [row,h]
  simp [Fin.sum_univ_succ,Units.smul_def,chord,bridge,D]
  abel

theorem row35 (x : Fin 7 → V3) :
    row x 35 = -chord x + bridge x - x 6 := by
  have h : Slack.word 35 = ![1,-1,1,1,1,-1,-1] := by decide +kernel
  rw [row,h]
  simp [Fin.sum_univ_succ,Units.smul_def,chord,bridge,D]
  abel

theorem row60 (x : Fin 7 → V3) :
    row x 60 = -chord x - bridge x + x 6 := by
  have h : Slack.word 60 = ![1,-1,-1,-1,-1,1,1] := by decide +kernel
  rw [row,h]
  simp [Fin.sum_univ_succ,Units.smul_def,chord,bridge,D]
  abel

theorem row61 (x : Fin 7 → V3) :
    row x 61 = -chord x - bridge x - x 6 := by
  have h : Slack.word 61 = ![1,-1,-1,-1,-1,1,-1] := by decide +kernel
  rw [row,h]
  simp [Fin.sum_univ_succ,Units.smul_def,chord,bridge,D]
  abel

theorem signed_rect {a b c : V3} (h1 : ‖-a+b+c‖^2 = 1) (h2 : ‖-a+b-c‖^2 = 1)
    (h3 : ‖-a-b+c‖^2 = 1) (h4 : ‖-a-b-c‖^2 = 1) :
    inner ℝ a b = 0 ∧ inner ℝ a c = 0 ∧ inner ℝ b c = 0 ∧
    ‖a‖^2 + ‖b‖^2 + ‖c‖^2 = 1 := by
  simp only [norm_add_sq_real,norm_sub_sq_real,norm_neg,inner_add_left,inner_sub_left,
    inner_neg_left] at h1 h2 h3 h4
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h1,h2,h3,h4]

theorem Input.rectangle (h : Input x) :
    inner ℝ (chord x) (bridge x) = 0 ∧ inner ℝ (chord x) (x 6) = 0 ∧
      inner ℝ (bridge x) (x 6) = 0 ∧
      ‖chord x‖^2 + ‖bridge x‖^2 + ‖x 6‖^2 = 1 := by
  apply signed_rect
  · rw [← row34]; exact h.hit (by decide +kernel)
  · rw [← row35]; exact h.hit (by decide +kernel)
  · rw [← row60]; exact h.hit (by decide +kernel)
  · rw [← row61]; exact h.hit (by decide +kernel)

theorem Input.center_eq (h : Input x) : center x = ‖x 1‖^2 + left x + right x := by
  have h1 := h.geometry.1
  have h2 := h.rectangle.2.1
  unfold center N left right chord at *
  simp only [inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq] at h1 h2 ⊢
  rw [real_inner_comm (x 0) (x 1),real_inner_comm (x 0) (x 4),
      real_inner_comm (x 0) (x 5),real_inner_comm (x 0) (x 6)] at h1
  rw [real_inner_comm (x 1) (x 4),real_inner_comm (x 1) (x 5),
    real_inner_comm (x 1) (x 6)]
  linarith only [h1,h2]

theorem Input.tilt_eq (h : Input x) : tilt x = right x - left x := by
  have he := h.rectangle.1
  rw [bridge,inner_sub_right,inner_add_right,← left,← right,real_inner_comm (D x) (chord x),
    chord,inner_sub_right,h.geometry.2.1,sub_zero] at he
  unfold tilt
  linarith only [he]

theorem Input.prices (h : Input x) :
    northPrice x = ‖x 1‖^2 + 2*right x ∧ southPrice x = ‖x 1‖^2 + 2*left x := by
  rw [northPrice,southPrice,inner_add_left,inner_sub_left,← center,← tilt,
    h.center_eq,h.tilt_eq]
  constructor <;> ring

theorem Input.cross_pos (h : Input x) : 0 < left x ∧ 0 < right x := by
  obtain ⟨_,_,hn,hs⟩ := h.projections
  rw [← northPrice,h.prices.1] at hn
  rw [← southPrice,h.prices.2] at hs
  constructor <;> linarith only [hn,hs]

theorem word2 (x : Fin 7 → V3) :
    row x 2 = -row x 61 + x 0 + x 0 := by
  have h : Slack.word 2 = ![1,1,1,1,1,-1,1] := by decide +kernel
  have k : Slack.word 61 = ![1,-1,-1,-1,-1,1,-1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def]
  abel

theorem Input.obtuse (h : Input x) : inner ℝ (x 0) (x 1) < 0 := by
  have p := h.miss (q := 29) (by decide +kernel)
  have m := h.miss (q := 2) (by decide +kernel)
  rw [word29,show -row x 34 + x 0 + x 0 = -(row x 34 - x 0 - x 0) by abel,norm_neg] at p
  rw [word2,show -row x 61 + x 0 + x 0 = -(row x 61 - x 0 - x 0) by abel,norm_neg] at m
  have hp := flip_strict (h.hit (q := 34) (by decide +kernel)) p
  have hm := flip_strict (h.hit (q := 61) (by decide +kernel)) m
  rw [row34] at hp
  rw [row61] at hm
  simp only [chord,inner_add_left,inner_sub_left,inner_neg_left,real_inner_self_eq_norm_sq]
    at hp hm
  rw [real_inner_comm]
  linarith only [hp,hm]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
