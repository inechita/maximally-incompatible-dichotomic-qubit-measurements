import QubitMeasurements.Seven.SplitPairOrder

/-! The native orthogonal frame and its four tail projections. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 10 → ℝ}

def z (x : Fin 7 → V3) := x 0 - x 1
def hsum (x : Fin 7 → V3) := x 2 + x 3 + x 4 + x 5
def total (x : Fin 7 → V3) := x 0 + x 1

theorem Entries.frame (e : Entries x w) :
    inner ℝ (z x) (x 6) = 0 ∧ inner ℝ (z x) (hsum x) = 0 ∧
    inner ℝ (x 6) (hsum x) = 0 ∧ inner ℝ (hsum x) (total x) = 0 := by
  rw [real_inner_comm (hsum x) (x 6),real_inner_comm (total x) (hsum x)]
  simp only [z,hsum,total,inner_sub_left,inner_add_left,inner_add_right,e.g06,e.g16,
    e.g02,e.g03,e.g04,e.g05,e.g12,e.g13,e.g14,e.g15,e.g26,e.g36,e.g46,e.g56]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Entries.chord (e : Entries x w) :
    inner ℝ (z x) (x 2) = -(left w + gap w) ∧ inner ℝ (z x) (x 5) = -right w ∧
    inner ℝ (z x) (x 3) = left w ∧ inner ℝ (z x) (x 4) = right w + gap w := by
  simp only [z,inner_sub_left,e.g02,e.g12,e.g05,e.g15,e.g03,e.g13,e.g04,e.g14,
    left,right,gap]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Entries.last (e : Entries x w) :
    inner ℝ (x 6) (x 2) = -west w ∧ inner ℝ (x 6) (x 5) = west w+loss w ∧
    inner ℝ (x 6) (x 3) = -(east w+loss w) ∧ inner ℝ (x 6) (x 4) = east w := by
  rw [real_inner_comm (x 2) (x 6),real_inner_comm (x 5) (x 6),
    real_inner_comm (x 3) (x 6),real_inner_comm (x 4) (x 6),e.g26,e.g56,e.g36,e.g46,
    west,east,loss]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Expansion.axes (h : Expansion x w) :
    0 < ‖z x‖^2 ∧ 0 < ‖x 6‖^2 ∧ 0 < ‖hsum x‖^2 := by
  have hz : z x ≠ 0 := by
    intro he
    have hf := h.entries.chord.2.2.1
    rw [he,inner_zero_left] at hf
    exact h.left_pos.ne hf
  have hg : x 6 ≠ 0 := by
    intro he
    have hf := h.entries.last.2.2.2
    rw [he,inner_zero_left] at hf
    exact h.east_pos.ne hf
  have hu : hsum x ≠ 0 := by
    have hp : 0 < inner ℝ (x 2) (hsum x) := by
      rw [hsum,inner_add_right,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
        h.entries.g23,h.entries.g24,h.entries.g25]
      exact add_pos (add_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) h.left_pos)
        h.gap_pos) h.west_pos
    intro he
    rw [he,inner_zero_right] at hp
    exact lt_irrefl _ hp
  exact ⟨pow_pos (norm_pos_iff.mpr hz) 2,pow_pos (norm_pos_iff.mpr hg) 2,
    pow_pos (norm_pos_iff.mpr hu) 2⟩

theorem Expansion.gap_gt (h : Expansion x w) (ho : ‖x 0‖ ≤ ‖x 1‖) :
    right w < gap w := by
  obtain ⟨ha,hb,hc,hd⟩ := h.entries.frame
  have hp := ThirdPole.frame_sign (a := z x) (b := -x 6) (c := hsum x)
    (u := -x 4) (v := total x)
    (by rw [inner_neg_right,ha,neg_zero]) hb (by rw [inner_neg_left,hc,neg_zero])
    h.axes.1 h.axes.2.2
    (by rw [inner_neg_right,h.entries.chord.2.2.2]
        exact neg_nonpos.mpr (add_pos h.right_pos h.gap_pos).le)
    (by rw [z,total,inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq,real_inner_comm (x 0) (x 1)]
        linarith only [pow_le_pow_left₀ (norm_nonneg _) ho 2])
    (by rw [inner_neg_left,inner_neg_right,neg_neg,h.entries.last.2.2.2]; exact h.east_pos)
    (by rw [inner_neg_left,real_inner_comm,total,inner_add_left,h.entries.g06,h.entries.g16]
        have ht := h.axis_pos
        unfold axis at ht
        linarith only [ht]) hd
  rw [inner_neg_left,real_inner_comm,total,inner_add_left,h.entries.g04,h.entries.g14] at hp
  unfold right gap
  linarith only [hp,h.pos 5,h.pos 9]

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
