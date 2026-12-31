import QubitMeasurements.Seven.CrossPairGram

/-! Three strict misses supply the two plane weights and their common strict gap. -/

namespace QubitSettings.Seven.Census.Thirteen.CrossPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 12 → ℝ}

def gap (w : Fin 12 → ℝ) := w 0 + w 5 + w 11
def west (w : Fin 12 → ℝ) := w 6 + w 10 + w 11
def east (w : Fin 12 → ℝ) := w 3 + w 9 + w 11
def left (w : Fin 12 → ℝ) := w 1 + w 2
def right (w : Fin 12 → ℝ) := w 4 + w 7

theorem Expansion.positive_at (h : Expansion x w) {q : Fin 64} (hq : q ∉ local157)
    (b : Fin 12 → ℤ) (hb : ∀ a, rays a (Slack.word q) = b a) :
    0 < ∑ a, w a * (b a : ℝ) := by
  have hp := h.slack (Slack.word q)
  have hn := h.toInput.miss hq
  unfold row at hn
  simp only [hb] at hp
  linarith only [hp,hn]

theorem Expansion.strict_weights (h : Expansion x w) :
    0 < gap w ∧ 0 < west w ∧ 0 < east w := by
  have h39 := h.positive_at (q := 39) (by decide +kernel)
    ![1,0,0,0,0,1,0,0,0,0,0,1] (by decide +kernel)
  have h49 := h.positive_at (q := 49) (by decide +kernel)
    ![0,0,0,0,0,0,1,0,0,0,1,1] (by decide +kernel)
  have h59 := h.positive_at (q := 59) (by decide +kernel)
    ![0,0,0,1,0,0,0,0,0,1,0,1] (by decide +kernel)
  rw [sum12] at h39
  change 0 < w 0 * (((1 : ℤ) : ℝ)) +
      w 1 * (((0 : ℤ) : ℝ)) +
      w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) +
      w 4 * (((0 : ℤ) : ℝ)) +
      w 5 * (((1 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) +
      w 7 * (((0 : ℤ) : ℝ)) +
      w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) +
      w 10 * (((0 : ℤ) : ℝ)) +
      w 11 * (((1 : ℤ) : ℝ)) at h39
  rw [sum12] at h49
  change 0 < w 0 * (((0 : ℤ) : ℝ)) +
      w 1 * (((0 : ℤ) : ℝ)) +
      w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) +
      w 4 * (((0 : ℤ) : ℝ)) +
      w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((1 : ℤ) : ℝ)) +
      w 7 * (((0 : ℤ) : ℝ)) +
      w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) +
      w 10 * (((1 : ℤ) : ℝ)) +
      w 11 * (((1 : ℤ) : ℝ)) at h49
  rw [sum12] at h59
  change 0 < w 0 * (((0 : ℤ) : ℝ)) +
      w 1 * (((0 : ℤ) : ℝ)) +
      w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((1 : ℤ) : ℝ)) +
      w 4 * (((0 : ℤ) : ℝ)) +
      w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) +
      w 7 * (((0 : ℤ) : ℝ)) +
      w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ)) +
      w 10 * (((0 : ℤ) : ℝ)) +
      w 11 * (((1 : ℤ) : ℝ)) at h59
  norm_num at h39 h49 h59
  unfold gap west east
  exact ⟨by linarith only [h39],by linarith only [h49],by linarith only [h59]⟩

theorem Expansion.sides (h : Expansion x w) : 0 ≤ left w ∧ 0 ≤ right w :=
  ⟨add_nonneg (h.pos 1) (h.pos 2),add_nonneg (h.pos 4) (h.pos 7)⟩

theorem pair_pos {a b : V3} (h : 0 < inner ℝ a b) : 0 < ‖a‖ ∧ 0 < ‖b‖ := by
  constructor
  · apply norm_pos_iff.mpr
    intro he
    rw [he,inner_zero_left] at h
    exact lt_irrefl _ h
  · apply norm_pos_iff.mpr
    intro he
    rw [he,inner_zero_right] at h
    exact lt_irrefl _ h

theorem Expansion.lengths (h : Expansion x w) :
    (0 < ‖x 2‖ ∧ 0 < ‖x 5‖) ∧ (0 < ‖x 4‖ ∧ 0 < ‖x 3‖) := by
  obtain ⟨_,hu,hv⟩ := h.strict_weights
  refine ⟨pair_pos ?_,pair_pos ?_⟩
  · rw [h.entries.g25]; exact hu
  · rw [real_inner_comm,h.entries.g34]; exact hv

end

end QubitSettings.Seven.Census.Thirteen.CrossPair
