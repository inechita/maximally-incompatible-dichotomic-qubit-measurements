import QubitMeasurements.Seven.AxialPairGram

/-! Strict signs from missing contacts and the two exchanges that preserve all tight rows. -/

namespace QubitSettings.Seven.Census.Thirteen.AxialPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}

def left (w : Fin 11 → ℝ) := w 1 + w 2 + w 6 + w 10
def right (w : Fin 11 → ℝ) := w 5 + w 6 + w 10
def gap (w : Fin 11 → ℝ) := w 0
def offset (w : Fin 11 → ℝ) := w 3 + w 6 + w 10
def corner (w : Fin 11 → ℝ) := w 6 + w 8 + w 10
def west (w : Fin 11 → ℝ) := -w 6 + w 7 - w 10
def east (w : Fin 11 → ℝ) := w 4 - w 6

theorem Expansion.positive_at (h : Expansion x w) {q : Fin 64} (hq : q ∉ local689)
    (b : Fin 11 → ℤ) (hb : ∀ a, rays a (Slack.word q) = b a) :
    0 < ∑ a, w a * (b a : ℝ) := by
  have hp := h.slack (Slack.word q)
  have hn := h.toInput.miss hq
  unfold row at hn
  simp only [hb] at hp
  linarith only [hp,hn]

theorem Expansion.left_pos (h : Expansion x w) : 0 < left w := by
  have hp := h.positive_at (q := 40) (by decide +kernel)
    ![0,1,1,0,0,0,1,0,0,0,1] (by decide +kernel)
  rw [sum11] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((1 : ℤ) : ℝ)) + w 2 * (((1 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) + w 10 * (((1 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold left
  linarith only [hp]

theorem Expansion.right_pos (h : Expansion x w) : 0 < right w := by
  have hp := h.positive_at (q := 60) (by decide +kernel)
    ![0,0,0,0,0,1,1,0,0,0,1] (by decide +kernel)
  rw [sum11] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((1 : ℤ) : ℝ)) +
      w 6 * (((1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) + w 10 * (((1 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold right
  linarith only [hp]

theorem Expansion.gap_pos (h : Expansion x w) : 0 < gap w := by
  have hp := h.positive_at (q := 39) (by decide +kernel)
    ![1,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
  rw [sum11] at hp
  change 0 < w 0 * (((1 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) + w 10 * (((0 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold gap
  linarith only [hp]

theorem Expansion.offset_pos (h : Expansion x w) : 0 < offset w := by
  have hp := h.positive_at (q := 51) (by decide +kernel)
    ![0,0,0,1,0,0,1,0,0,0,1] (by decide +kernel)
  rw [sum11] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) + w 10 * (((1 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold offset
  linarith only [hp]

theorem Expansion.corner_pos (h : Expansion x w) : 0 < corner w := by
  have hp := h.positive_at (q := 50) (by decide +kernel)
    ![0,0,0,0,0,0,1,0,1,0,1] (by decide +kernel)
  rw [sum11] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) + w 10 * (((1 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold corner
  linarith only [hp]

theorem Expansion.west_offset_pos (h : Expansion x w) : 0 < west w + offset w := by
  have hp := h.positive_at (q := 49) (by decide +kernel)
    ![0,0,0,1,0,0,0,1,0,0,0] (by decide +kernel)
  rw [sum11] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) + w 10 * (((0 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold west offset
  linarith only [hp]

theorem Expansion.east_offset_pos (h : Expansion x w) : 0 < east w + offset w := by
  have hp := h.positive_at (q := 59) (by decide +kernel)
    ![0,0,0,1,1,0,0,0,0,0,1] (by decide +kernel)
  rw [sum11] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((1 : ℤ) : ℝ)) + w 4 * (((1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) + w 10 * (((1 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold east offset
  linarith only [hp]

theorem Expansion.west_corner_pos (h : Expansion x w) : 0 < west w + corner w := by
  have hp := h.positive_at (q := 34) (by decide +kernel)
    ![0,0,0,0,0,0,0,1,1,0,0] (by decide +kernel)
  rw [sum11] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((1 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) + w 10 * (((0 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold west corner
  linarith only [hp]

theorem Expansion.east_corner_pos (h : Expansion x w) : 0 < east w + corner w := by
  have hp := h.positive_at (q := 54) (by decide +kernel)
    ![0,0,0,0,1,0,0,0,1,0,1] (by decide +kernel)
  rw [sum11] at hp
  change 0 < w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) + w 10 * (((1 : ℤ) : ℝ)) at hp
  norm_num at hp
  unfold east corner
  linarith only [hp]

theorem matched23 : CrossPair.matched local689 2 3 := by
  unfold CrossPair.matched
  decide +kernel

theorem matched45 : CrossPair.matched local689 4 5 := by
  unfold CrossPair.matched
  decide +kernel

theorem Expansion.orders (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 2‖ ≤ ‖x 3‖ ∧ ‖x 4‖ ≤ ‖x 5‖ := by
  have hc : 0 < inner ℝ (x 2) (x 3) := by rw [h.entries.g23]; exact h.left_pos
  have he : 0 < inner ℝ (x 4) (x 5) := by rw [h.entries.g45]; exact h.right_pos
  obtain ⟨a,b⟩ := CrossPair.pair_pos hc
  obtain ⟨c,d⟩ := CrossPair.pair_pos he
  have ht := h.toInput
  exact ⟨CrossPair.order_of_matched ht.cap ht.pattern ho matched23
      ⟨48,by decide +kernel,by decide +kernel⟩ a b,
    CrossPair.order_of_matched ht.cap ht.pattern ho matched45
      ⟨3,by decide +kernel,by decide +kernel⟩ c d⟩

end

end QubitSettings.Seven.Census.Thirteen.AxialPair
