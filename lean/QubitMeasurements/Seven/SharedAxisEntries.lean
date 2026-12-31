import QubitMeasurements.Seven.SharedAxisTen

/-! All 21 off-diagonal entries from mixed differences. This works on the full cube, before merging any columns. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


variable {w : Fin 10 → ℝ}

theorem Expansion.diff (h : Expansion x w) {i j : Fin 7} (hij : i ≠ j)
    (b : Fin 10 → ℤ) (hb : ∀ a, SixContacts.mixed (rays a) i j = b a) :
    inner ℝ (x i) (x j) = -∑ a, w a * (b a : ℝ) := by
  have hm : (∑ a, w a * (rays a 1 : ℝ)) - (∑ a, w a * (rays a (SixContacts.flip 1 i) : ℝ)) -
      (∑ a, w a * (rays a (SixContacts.flip 1 j) : ℝ)) +
      (∑ a, w a * (rays a (SixContacts.flip (SixContacts.flip 1 i) j) : ℝ)) =
        ∑ a, w a * (b a : ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hb a]
    unfold SixContacts.mixed
    push_cast
    ring
  linarith only [hm,SixContacts.square_diff x hij,h.slack 1,h.slack (SixContacts.flip 1 i),
    h.slack (SixContacts.flip 1 j),h.slack (SixContacts.flip (SixContacts.flip 1 i) j)]

structure Entries (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  g01 : inner ℝ (x 0) (x 1) = -w 3 - w 6 - w 7 - w 9
  g02 : inner ℝ (x 0) (x 2) = w 2 + w 9
  g03 : inner ℝ (x 0) (x 3) = -w 2 - w 9
  g04 : inner ℝ (x 0) (x 4) = w 3 + w 9
  g05 : inner ℝ (x 0) (x 5) = w 6 + w 9
  g06 : inner ℝ (x 0) (x 6) = w 7 - w 9
  g12 : inner ℝ (x 1) (x 2) = -w 1 - w 5
  g13 : inner ℝ (x 1) (x 3) = w 4 + w 5
  g14 : inner ℝ (x 1) (x 4) = w 1 + w 3 + w 9
  g15 : inner ℝ (x 1) (x 5) = w 4 + w 6 + w 9
  g16 : inner ℝ (x 1) (x 6) = w 7 - w 9
  g23 : inner ℝ (x 2) (x 3) = w 2 + w 5 + w 9
  g24 : inner ℝ (x 2) (x 4) = w 1
  g25 : inner ℝ (x 2) (x 5) = -w 0 - w 9
  g26 : inner ℝ (x 2) (x 6) = w 0 + w 9
  g34 : inner ℝ (x 3) (x 4) = w 8 + w 9
  g35 : inner ℝ (x 3) (x 5) = -w 4
  g36 : inner ℝ (x 3) (x 6) = -w 8 - w 9
  g45 : inner ℝ (x 4) (x 5) = 0
  g46 : inner ℝ (x 4) (x 6) = w 8 + w 9
  g56 : inner ℝ (x 5) (x 6) = w 0 + w 9

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem Expansion.entries (h : Expansion x w) : Entries x w := by
  constructor
  · rw [h.diff (i := 0) (j := 1) (by decide) ![0,0,0,1,0,0,1,1,0,1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((1 : ℤ) : ℝ)) + w 7 * (((1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 0) (j := 2) (by decide) ![0,0,-1,0,0,0,0,0,0,-1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((-1 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((-1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 0) (j := 3) (by decide) ![0,0,1,0,0,0,0,0,0,1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((1 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 0) (j := 4) (by decide) ![0,0,0,-1,0,0,0,0,0,-1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((-1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((-1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 0) (j := 5) (by decide) ![0,0,0,0,0,0,-1,0,0,-1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((-1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((-1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 0) (j := 6) (by decide) ![0,0,0,0,0,0,0,-1,0,1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((-1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 1) (j := 2) (by decide) ![0,1,0,0,0,1,0,0,0,0] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((1 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((1 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 1) (j := 3) (by decide) ![0,0,0,0,-1,-1,0,0,0,0] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((-1 : ℤ) : ℝ)) + w 5 * (((-1 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 1) (j := 4) (by decide) ![0,-1,0,-1,0,0,0,0,0,-1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((-1 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((-1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((-1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 1) (j := 5) (by decide) ![0,0,0,0,-1,0,-1,0,0,-1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((-1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((-1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((-1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 1) (j := 6) (by decide) ![0,0,0,0,0,0,0,-1,0,1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((-1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 2) (j := 3) (by decide) ![0,0,-1,0,0,-1,0,0,0,-1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((-1 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((-1 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((-1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 2) (j := 4) (by decide) ![0,-1,0,0,0,0,0,0,0,0] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((-1 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ))) = _
    norm_num
  · rw [h.diff (i := 2) (j := 5) (by decide) ![1,0,0,0,0,0,0,0,0,1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((1 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 2) (j := 6) (by decide) ![-1,0,0,0,0,0,0,0,0,-1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((-1 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((-1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 3) (j := 4) (by decide) ![0,0,0,0,0,0,0,0,-1,-1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((-1 : ℤ) : ℝ)) +
      w 9 * (((-1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 3) (j := 5) (by decide) ![0,0,0,0,1,0,0,0,0,0] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ))) = _
    norm_num
  · rw [h.diff (i := 3) (j := 6) (by decide) ![0,0,0,0,0,0,0,0,1,1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 4) (j := 5) (by decide) ![0,0,0,0,0,0,0,0,0,0] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ))) = _
    norm_num
  · rw [h.diff (i := 4) (j := 6) (by decide) ![0,0,0,0,0,0,0,0,-1,-1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((-1 : ℤ) : ℝ)) +
      w 9 * (((-1 : ℤ) : ℝ))) = _
    norm_num
    ring
  · rw [h.diff (i := 5) (j := 6) (by decide) ![-1,0,0,0,0,0,0,0,0,-1] (by decide +kernel)]
    rw [Rectangle.sum10]
    change -(w 0 * (((-1 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((-1 : ℤ) : ℝ))) = _
    norm_num
    ring

theorem Expansion.positive_m (h : Expansion x w) : 0 < w 3 + w 9 := by
  have he : ∀ a, rays a (Slack.word 28) = ![0,0,0,1,0,0,0,0,0,1] a := by decide +kernel
  have hp := h.slack (Slack.word 28)
  have hm := h.toInput.miss (q := 28) (by decide +kernel)
  unfold row at hm
  simp only [he] at hp
  rw [Rectangle.sum10] at hp
  change _ = 8 * (w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ))) at hp
  norm_num at hp
  linarith only [hp,hm]

theorem Expansion.positive_n (h : Expansion x w) : 0 < w 6 + w 9 := by
  have he : ∀ a, rays a (Slack.word 2) = ![0,0,0,0,0,0,1,0,0,1] a := by decide +kernel
  have hp := h.slack (Slack.word 2)
  have hm := h.toInput.miss (q := 2) (by decide +kernel)
  unfold row at hm
  simp only [he] at hp
  rw [Rectangle.sum10] at hp
  change _ = 8 * (w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ))) at hp
  norm_num at hp
  linarith only [hp,hm]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
