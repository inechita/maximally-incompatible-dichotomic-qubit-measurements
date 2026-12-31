import QubitMeasurements.Seven.SplitPairGram

/-! The exchanged contacts and the strictly positive weights. In particular the old zero at row 50 is lost. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 10 → ℝ}

def gap (w : Fin 10 → ℝ) := w 0 + w 5
def west (w : Fin 10 → ℝ) := w 6
def east (w : Fin 10 → ℝ) := w 3 + w 9
def left (w : Fin 10 → ℝ) := w 1 + w 2
def right (w : Fin 10 → ℝ) := w 4
def loss (w : Fin 10 → ℝ) := w 7
def axis (w : Fin 10 → ℝ) := w 8 + w 9

theorem Expansion.positive_at (h : Expansion x w) {q : Fin 64} (hq : q ∉ local316)
    (b : Fin 10 → ℤ) (hb : ∀ a, rays a (Slack.word q) = b a) :
    0 < ∑ a, w a * (b a : ℝ) := by
  have hp := h.slack (Slack.word q)
  have hn := h.toInput.miss hq
  unfold row at hn
  simp only [hb] at hp
  linarith only [hp,hn]

theorem Expansion.gap_pos (h : Expansion x w) : 0 < gap w := by
  have hp := h.positive_at (q := 39) (by decide +kernel)
    ![1,0,0,0,0,1,0,0,0,0] (by decide +kernel)
  rw [sum10] at hp
  change 0 < w 0 * (((1 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((1 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold gap
  linarith only [hp]

theorem Expansion.left_pos (h : Expansion x w) : 0 < left w := by
  have hp := h.positive_at (q := 40) (by decide +kernel)
    ![0,1,1,0,0,0,0,0,0,0] (by decide +kernel)
  rw [sum10] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((1 : ℤ) : ℝ)) + w 2 * (((1 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold left
  linarith only [hp]

theorem Expansion.west_pos (h : Expansion x w) : 0 < west w := by
  have hp := h.positive_at (q := 49) (by decide +kernel)
    ![0,0,0,0,0,0,1,0,0,0] (by decide +kernel)
  rw [sum10] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold west
  linarith only [hp]

theorem Expansion.loss_pos (h : Expansion x w) : 0 < loss w := by
  have hp := h.positive_at (q := 50) (by decide +kernel)
    ![0,0,0,0,0,0,0,1,0,0] (by decide +kernel)
  rw [sum10] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold loss
  linarith only [hp]

theorem Expansion.east_pos (h : Expansion x w) : 0 < east w := by
  have hp := h.positive_at (q := 59) (by decide +kernel)
    ![0,0,0,1,0,0,0,0,0,1] (by decide +kernel)
  rw [sum10] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold east
  linarith only [hp]

theorem Expansion.right_pos (h : Expansion x w) : 0 < right w := by
  have hp := h.positive_at (q := 60) (by decide +kernel)
    ![0,0,0,0,1,0,0,0,0,0] (by decide +kernel)
  rw [sum10] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold right
  linarith only [hp]

theorem Expansion.axis_pos (h : Expansion x w) : 0 < axis w := by
  have hp := h.positive_at (q := 0) (by decide +kernel)
    ![0,0,0,0,0,0,0,0,1,1] (by decide +kernel)
  rw [sum10] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold axis
  linarith only [hp]

theorem Expansion.lengths (h : Expansion x w) : 0 < ‖x 0‖ ∧ 0 < ‖x 1‖ := by
  have hp : inner ℝ (x 0) (x 1) < 0 := by
    rw [h.entries.g01]
    have hh := h.axis_pos
    unfold axis at hh
    linarith only [hh]
  constructor
  · apply norm_pos_iff.mpr
    intro hz
    rw [hz,inner_zero_left] at hp
    exact lt_irrefl _ hp
  · apply norm_pos_iff.mpr
    intro hz
    rw [hz,inner_zero_right] at hp
    exact lt_irrefl _ hp

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
