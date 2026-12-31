import QubitMeasurements.Seven.CornerPairFrame

/-! The relation among the three native signed forms gives a uniform frame loss, including tied weights. -/

namespace QubitSettings.Seven.Census.Thirteen.CornerPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

theorem link152 (u : Fin 7 → V3) :
    combination u 1 + combination u 5 - combination u 2 = u 6 := by
  have hs : ∀ i, factors 1 i + factors 5 i - factors 2 i = if i = 6 then 1 else 0 :=
    by decide +kernel
  unfold combination
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [← add_smul, ← sub_smul, ← Int.cast_add, ← Int.cast_sub,hs]
  simp

def Low (w : Fin 9 → ℝ) (i : Fin 9) : Prop :=
  w i ≤ w 1 ∧ w i ≤ w 5 ∧ w i ≤ w 2

theorem Expansion.loss (h : Expansion x w) {i : Fin 9} (hl : Low w i) :
    2 / 3 * w i ≤ originalBudget x := by
  obtain ⟨u,hu⟩ := directions_exist x
  have hb := h.frame hu
  rw [penalty,sum9] at hb
  have hf := OffsetPair.triple (combination u 1) (combination u 5) (combination u 2)
    (by rw [link152,hu.unit])
  linarith only [hb, mul_le_mul_of_nonneg_left hf (h.pos i),
    mul_le_mul_of_nonneg_right hl.1 (sq_nonneg ‖combination u 1‖),
    mul_le_mul_of_nonneg_right hl.2.1 (sq_nonneg ‖combination u 5‖),
    mul_le_mul_of_nonneg_right hl.2.2 (sq_nonneg ‖combination u 2‖),
    mul_nonneg (h.pos 0) (sq_nonneg ‖combination u 0‖),
    mul_nonneg (h.pos 3) (sq_nonneg ‖combination u 3‖),
    mul_nonneg (h.pos 4) (sq_nonneg ‖combination u 4‖),
    mul_nonneg (h.pos 6) (sq_nonneg ‖combination u 6‖),
    mul_nonneg (h.pos 7) (sq_nonneg ‖combination u 7‖),
    mul_nonneg (h.pos 8) (sq_nonneg ‖combination u 8‖)]

theorem Expansion.score (h : Expansion x w) {i : Fin 9} (hl : Low w i)
    (he : 13053 * mass w ≤ 10000 * (∑ j, ‖x j‖^2) + 15368 * w i) :
    normSum x < benchmark := by
  have hb := h.loss hl
  unfold originalBudget at hb
  by_contra! ht
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ht) 2
  linarith only [h.total_trace,he,hb,hs,h.pos i]

end

end QubitSettings.Seven.Census.Thirteen.CornerPair
