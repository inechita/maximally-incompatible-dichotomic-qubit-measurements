import QubitMeasurements.Seven.ThirdPoleRank

/-! Native contact geometry and the strict projected sign at the additional pole. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open SharedAxis (N D north south word63 word39 word32 word56 flip_strict flip_tie
  chord left right bridge row34 row35 row60 row61 signed_rect pole depth reach)

theorem Input.poles (h : Input x) :
    ‖N x + D x‖^2 = 1 ∧ ‖N x - D x‖^2 = 1 := by
  rw [← north,← south]
  exact ⟨h.hit (by decide +kernel),h.hit (by decide +kernel)⟩

theorem Input.projections (h : Input x) :
    inner ℝ (N x + D x) (x 0) = ‖x 0‖^2 ∧
    inner ℝ (N x - D x) (x 0) = ‖x 0‖^2 ∧
    ‖x 1‖^2 < inner ℝ (N x + D x) (x 1) ∧
    ‖x 1‖^2 < inner ℝ (N x - D x) (x 1) := by
  obtain ⟨hp,hm⟩ := h.poles
  refine ⟨flip_tie hp ?_,flip_tie hm ?_,flip_strict hp ?_,flip_strict hm ?_⟩
  · rw [← north,← word63]
    exact h.hit (by decide +kernel)
  · rw [← south,← word39]
    exact h.hit (by decide +kernel)
  · rw [← north,← word32]
    exact h.miss (by decide +kernel)
  · rw [← south,← word56]
    exact h.miss (by decide +kernel)

theorem Input.geometry (h : Input x) :
    inner ℝ (N x) (x 0) = ‖x 0‖ ^ 2 ∧ inner ℝ (D x) (x 0) = 0 ∧
    inner ℝ (D x) (N x) = 0 ∧ ‖x 1‖^2 < SharedAxis.center x := by
  obtain ⟨ha,hb,hc,hd⟩ := h.projections
  obtain ⟨hp,hm⟩ := h.poles
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm
  rw [inner_add_left] at ha hc
  rw [inner_sub_left] at hb hd
  unfold SharedAxis.center
  rw [real_inner_comm (N x) (D x)]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hc,hd,hp,hm]

theorem Input.pole_sum (h : Input x) : ‖N x‖^2 + ‖D x‖^2 = 1 := by
  obtain ⟨hp,hm⟩ := h.poles
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm
  linarith only [hp,hm]

theorem Input.rectangle (h : Input x) :
    inner ℝ (chord x) (bridge x) = 0 ∧ inner ℝ (chord x) (x 6) = 0 ∧
      inner ℝ (bridge x) (x 6) = 0 ∧
      ‖chord x‖^2 + ‖bridge x‖^2 + ‖x 6‖^2 = 1 := by
  apply signed_rect
  · rw [← row34]; exact h.hit (by decide +kernel)
  · rw [← row35]; exact h.hit (by decide +kernel)
  · rw [← row60]; exact h.hit (by decide +kernel)
  · rw [← row61]; exact h.hit (by decide +kernel)

theorem Input.center_eq (h : Input x) : SharedAxis.center x = ‖x 1‖^2 + left x + right x := by
  have h1 := h.geometry.1
  have h2 := h.rectangle.2.1
  unfold SharedAxis.center N left right chord at *
  simp only [inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq] at h1 h2 ⊢
  rw [real_inner_comm (x 0) (x 1),real_inner_comm (x 0) (x 4),
      real_inner_comm (x 0) (x 5),real_inner_comm (x 0) (x 6)] at h1
  rw [real_inner_comm (x 1) (x 4),real_inner_comm (x 1) (x 5),
    real_inner_comm (x 1) (x 6)]
  linarith only [h1,h2]

theorem Input.last_pos (h : Input x) : 0 < ‖x 6‖^2 := by
  have e : row x 1 = row x 0 - x 6 - x 6 := by
    have p : Slack.word 1 = ![1,1,1,1,1,1,-1] := by decide +kernel
    have q : Slack.word 0 = ![1,1,1,1,1,1,1] := by decide +kernel
    rw [row,row,p,q]
    simp [Fin.sum_univ_succ,Units.smul_def]
    abel
  apply pow_pos
  apply norm_pos_iff.mpr
  intro he
  have hm := h.miss (q := 1) (by decide +kernel)
  rw [e,he,sub_zero,sub_zero,h.hit (q := 0) (by decide +kernel)] at hm
  exact lt_irrefl _ hm


variable {w : Fin 11 → ℝ}

def offset (w : Fin 11 → ℝ) := w 0 + w 8 + w 10
def tax (w : Fin 11 → ℝ) := (w 8+w 9+w 10) + (w 1+w 8+w 10)
def cost (x : Fin 7 → V3) (w : Fin 11 → ℝ) := ‖x 6‖^2 + tax w

theorem Expansion.obtuse (h : Expansion x w) : inner ℝ (x 0) (x 1) < 0 := by
  linarith only [h.entries.g01,h.axis_signs.1,h.pos 7]

theorem Expansion.side (h : Expansion x w) : inner ℝ (x 4) (x 5) < 0 := by
  linarith only [h.entries.g45,h.axis_signs.2]

theorem Entries.cross (h : Entries x w) :
    left x = w 0 + w 2 ∧ right x = w 0 + w 5 + w 10 := by
  rw [left,right,chord,inner_sub_left,inner_sub_left,h.g14,h.g15,h.g04,h.g05]
  constructor <;> ring

theorem Expansion.cross_pos (h : Expansion x w) :
    0 < left x ∧ 0 < right x := by
  obtain ⟨_,_,hn,hs⟩ := h.toInput.projections
  have hc := h.toInput.center_eq
  have ht : inner ℝ (D x) (x 1) = right x - left x := by
    rw [D,real_inner_comm,inner_add_right,h.entries.g12,h.entries.g13,
      h.entries.cross.1,h.entries.cross.2]
    ring
  rw [inner_add_left,← SharedAxis.center] at hn
  rw [inner_sub_left,← SharedAxis.center] at hs
  constructor <;> linarith only [hn,hs,hc,ht]

theorem Entries.axes (h : Entries x w) :
    inner ℝ (x 4) (pole x) = offset w ∧ inner ℝ (x 5) (pole x) = offset w := by
  rw [real_inner_comm (pole x) (x 4),real_inner_comm (pole x) (x 5)]
  have hu := h.cross
  unfold left right at hu
  simp only [pole,inner_add_left,inner_sub_left,hu.1,hu.2,
    h.g24,h.g25,h.g34,h.g35,real_inner_comm (x 4) (x 6),real_inner_comm (x 5) (x 6),
    h.g46,h.g56,offset]
  constructor <;> ring

theorem Expansion.pole_last (h : Expansion x w) :
    inner ℝ (pole x) (x 6) = -cost x w := by
  rw [pole,inner_sub_left,inner_add_left,inner_sub_left,h.toInput.rectangle.2.1,
    h.entries.g26,h.entries.g36,real_inner_self_eq_norm_sq,cost,tax]
  ring

theorem Entries.reach_eq (h : Entries x w) :
    reach x = ‖chord x‖^2 + left x + right x + 2*(inner ℝ (x 2) (x 3)-offset w) := by
  rw [reach,real_inner_comm,pole,inner_sub_right,inner_add_right,inner_sub_right,
    real_inner_self_eq_norm_sq,h.cross.1,h.cross.2,h.g23,offset]
  simp only [chord,inner_sub_left,h.g02,h.g03,h.g06,h.g12,h.g13,h.g16]
  ring

theorem Expansion.reach_pos (h : Expansion x w) : 0 < reach x := by
  rw [h.entries.reach_eq,h.entries.cross.1,h.entries.cross.2,h.entries.g23,offset]
  rw [chord,norm_sub_sq_real,real_inner_comm]
  linarith only [h.pos 2,h.pos 3,h.pos 6,h.pos 5,h.pos 10,h.obtuse,
    sq_nonneg ‖x 0‖,sq_nonneg ‖x 1‖]

theorem Expansion.cost_pos (h : Expansion x w) : 0 < cost x w := by
  unfold cost tax
  linarith only [h.toInput.last_pos,h.pos 8,h.pos 9,h.pos 10,h.pos 1]

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
