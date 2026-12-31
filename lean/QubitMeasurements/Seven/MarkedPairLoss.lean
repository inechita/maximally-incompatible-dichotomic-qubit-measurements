import QubitMeasurements.Seven.MarkedPairFrame

/-! The nine native forms split into three disjoint triples. Each recovers a unit direction. -/

namespace QubitSettings.Seven.Census.Thirteen.MarkedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}


def charge (w : Fin 9 → ℝ) := w 1 + w 6 + w 7

def least (w : Fin 9 → ℝ) (a b c : Fin 9) := min (w a) (min (w b) (w c))

def reserve (w : Fin 9 → ℝ) := least w 0 5 7 + least w 1 2 8 + least w 4 6 3

theorem triple_cost (h : Expansion x w) {u : Fin 7 → V3} (hu : Directions x u)
    (a b c : Fin 9) (j : Fin 7) (s : ℤ)
    (hs : ∀ i, factors a i + factors b i - factors c i = if i = j then s else 0)
    (hn : |s| = 1) :
    least w a b c ≤ 3 * (w a * ‖combination u a‖^2 + w b * ‖combination u b‖^2 +
      w c * ‖combination u c‖^2) := by
  have he : combination u a + combination u b - combination u c = (s : ℝ) • u j := by
    unfold combination
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [← add_smul, ← sub_smul, ← Int.cast_add, ← Int.cast_sub,hs]
    simp
  have hf := OffsetPair.triple (combination u a) (combination u b) (combination u c)
    (by rw [he,norm_smul,Real.norm_eq_abs,← Int.cast_abs,hn,hu.unit]; norm_num)
  have hm : 0 ≤ least w a b c := le_min (h.pos a) (le_min (h.pos b) (h.pos c))
  have ha : least w a b c ≤ w a := min_le_left _ _
  have hb : least w a b c ≤ w b := (min_le_right _ _).trans (min_le_left _ _)
  have hc : least w a b c ≤ w c := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left hf hm,
    mul_le_mul_of_nonneg_right ha (sq_nonneg ‖combination u a‖),
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖combination u b‖),
    mul_le_mul_of_nonneg_right hc (sq_nonneg ‖combination u c‖)]

theorem Expansion.loss (h : Expansion x w) : 2 / 3 * reserve w ≤ originalBudget x := by
  obtain ⟨u,hu⟩ := directions_exist x
  have hb := h.frame hu
  rw [penalty,sum9] at hb
  unfold reserve
  linarith only [hb,
    triple_cost h hu 0 5 7 6 1 (by decide +kernel) (by decide),
    triple_cost h hu 1 2 8 6 (-1) (by decide +kernel) (by decide),
    triple_cost h hu 4 6 3 0 1 (by decide +kernel) (by decide)]

theorem Expansion.score (h : Expansion x w) {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ reserve w)
    (he : 13053 * mass w ≤ 10000 * (∑ j, ‖x j‖^2) + 15368 * r) :
    normSum x < benchmark := by
  have hb := h.loss
  unfold originalBudget at hb
  by_contra! ht
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ht) 2
  linarith only [h.total_trace,he,hb,hs,hr,hl]

end

end QubitSettings.Seven.Census.Thirteen.MarkedPair
