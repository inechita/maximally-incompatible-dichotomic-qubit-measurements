import QubitMeasurements.Seven.SplitPairFlex

/-! The row-50 deficit enters both comparisons with the same coefficient. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 10 → ℝ}

theorem Expansion.deficit50 (h : Expansion x w) : 1 - ‖row x 50‖^2 = 8 * loss w := by
  have hb : ∀ a, rays a (Slack.word 50) = ![0,0,0,0,0,0,0,1,0,0] a := by decide +kernel
  have hp := h.slack (Slack.word 50)
  simp only [hb] at hp
  rw [sum10] at hp
  change _ = 8 * (w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ))) at hp
  norm_num at hp
  exact hp

def limited (i j : Fin 7) : Prop := ∀ q ∈ local316, Slack.word q j = -Slack.word q i →
  Transport.encode (SixContacts.flip (Slack.word q) j) ∈ insert 50 local316

theorem limited25 : limited 2 5 := by unfold limited; decide +kernel
theorem limited43 : limited 4 3 := by unfold limited; decide +kernel

theorem Expansion.limited_bound (h : Expansion x w) {i j : Fin 7} (hm : limited i j) :
    ∀ q ∈ local316, Slack.word q j = -Slack.word q i →
      1 - ‖row x (Transport.encode (SixContacts.flip (Slack.word q) j))‖^2 ≤ 8 * loss w := by
  intro q hq hs
  rcases Finset.mem_insert.mp (hm q hq hs) with he | ht
  · rw [he,h.deficit50]
  · rw [h.toInput.hit ht,sub_self]
    exact mul_nonneg (by norm_num) h.loss_pos.le

theorem Expansion.corrected (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 2‖ * ‖x 5‖ ≤ ‖x 5‖^2 + 2 * loss w ∧
    ‖x 4‖ * ‖x 3‖ ≤ ‖x 3‖^2 + 2 * loss w := by
  have ht := h.toInput
  have hw : 0 < inner ℝ (x 2) (x 5) := by rw [h.entries.g25]; exact h.west_pos
  have he : 0 < inner ℝ (x 3) (x 4) := by rw [h.entries.g34]; exact h.east_pos
  obtain ⟨hc,hf⟩ := CrossPair.pair_pos hw
  obtain ⟨hd,he'⟩ := CrossPair.pair_pos he
  exact ⟨order_of_bounded ht.cap ht.pattern ho h.loss_pos (h.limited_bound limited25)
      ⟨56,by decide +kernel,by decide +kernel⟩ hc hf,
    order_of_bounded ht.cap ht.pattern ho h.loss_pos (h.limited_bound limited43)
      ⟨56,by decide +kernel,by decide +kernel⟩ he' hd⟩

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
