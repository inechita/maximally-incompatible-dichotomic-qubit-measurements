import QubitMeasurements.Seven.SplitFrameFrame

/-! Three disjoint triples yield a lower bound on the frame loss without any ordering hypothesis. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}


def charge (w : Fin 9 → ℝ) := w 1 + w 6 + w 7

def other (w : Fin 9 → ℝ) := w 0 + w 2 + w 4

def part1 (w : Fin 9 → ℝ) := min (w 1) (min (w 2) (w 8))
def part6 (w : Fin 9 → ℝ) := min (w 6) (min (w 0) (w 5))
def part7 (w : Fin 9 → ℝ) := min (w 7) (min (w 4) (w 3))
def total (w : Fin 9 → ℝ) := part1 w + part6 w + part7 w

theorem triple_cost {u : Fin 7 → V3} (hu : Directions x u)
    (a b c : Fin 9) (j : Fin 7) (s : ℤ)
    (hs : ∀ i, factors a i + factors b i - factors c i = if i = j then s else 0)
    (hn : |s| = 1) :
    1 ≤ 3 * (‖combination u a‖^2 + ‖combination u b‖^2 + ‖combination u c‖^2) := by
  have he : combination u a + combination u b - combination u c = (s : ℝ) • u j := by
    unfold combination
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [← add_smul, ← sub_smul, ← Int.cast_add, ← Int.cast_sub,hs]
    simp
  exact OffsetPair.triple (combination u a) (combination u b) (combination u c)
    (by rw [he,norm_smul,Real.norm_eq_abs,← Int.cast_abs,hn,hu.unit]; norm_num)

theorem Expansion.total_nonneg (h : Expansion x w) : 0 ≤ total w := by
  unfold total part1 part6 part7
  exact add_nonneg (add_nonneg (le_min (h.pos 1) (le_min (h.pos 2) (h.pos 8)))
    (le_min (h.pos 6) (le_min (h.pos 0) (h.pos 5)))) (le_min (h.pos 7) (le_min (h.pos 4) (h.pos 3)))

theorem Expansion.loss (h : Expansion x w) : 2 / 3 * total w ≤ originalBudget x := by
  obtain ⟨u,hu⟩ := directions_exist x
  have hb := h.frame hu
  rw [penalty,sum9] at hb
  have bn (a : Fin 9) {z : ℝ} (h : 0 ≤ z) := mul_nonneg h (sq_nonneg ‖combination u a‖)
  have hs : 0 ≤ part1 w := le_min (h.pos 1) (le_min (h.pos 2) (h.pos 8))
  have ht : 0 ≤ part6 w := le_min (h.pos 6) (le_min (h.pos 0) (h.pos 5))
  have hv : 0 ≤ part7 w := le_min (h.pos 7) (le_min (h.pos 4) (h.pos 3))
  have h1 : part1 w ≤ w 1 := min_le_left _ _
  have h2 : part1 w ≤ w 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h8 : part1 w ≤ w 8 := (min_le_right _ _).trans (min_le_right _ _)
  have h6 : part6 w ≤ w 6 := min_le_left _ _
  have h0 : part6 w ≤ w 0 := (min_le_right _ _).trans (min_le_left _ _)
  have h5 : part6 w ≤ w 5 := (min_le_right _ _).trans (min_le_right _ _)
  have h7 : part7 w ≤ w 7 := min_le_left _ _
  have h4 : part7 w ≤ w 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : part7 w ≤ w 3 := (min_le_right _ _).trans (min_le_right _ _)
  unfold total
  linarith only [hb,
    mul_le_mul_of_nonneg_left (triple_cost hu 1 2 8 6 (-1) (by decide +kernel) (by decide)) hs,
    mul_le_mul_of_nonneg_left (triple_cost hu 0 5 6 6 1 (by decide +kernel) (by decide)) ht,
    mul_le_mul_of_nonneg_left (triple_cost hu 3 7 4 6 1 (by decide +kernel) (by decide)) hv,
    bn 0 (sub_nonneg.mpr h0),bn 1 (sub_nonneg.mpr h1),bn 2 (sub_nonneg.mpr h2),
    bn 3 (sub_nonneg.mpr h3),bn 4 (sub_nonneg.mpr h4),bn 5 (sub_nonneg.mpr h5),
    bn 6 (sub_nonneg.mpr h6),bn 7 (sub_nonneg.mpr h7),bn 8 (sub_nonneg.mpr h8)]

theorem Expansion.score (h : Expansion x w) {r : ℝ} (hr : 0 ≤ r) (hd : r ≤ total w)
    (he : 13053 * mass w ≤ 10000 * (∑ j, ‖x j‖^2) + 15368 * r) :
    normSum x < benchmark := by
  have hb := h.loss
  unfold originalBudget at hb
  by_contra! ht
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ht) 2
  linarith only [h.total_trace,he,hb,hs,hr,hd]

end

end QubitSettings.Seven.Census.Thirteen.SplitFrame
