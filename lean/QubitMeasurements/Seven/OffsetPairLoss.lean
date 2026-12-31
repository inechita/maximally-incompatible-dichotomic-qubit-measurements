import QubitMeasurements.Seven.OffsetPairFrame

/-! Two disjoint triples both recover the same unit direction. Charge their losses independently, allowing all ties. -/

namespace QubitSettings.Seven.Census.Thirteen.OffsetPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

theorem triple (p q r : V3) (he : ‖p + q - r‖ = 1) :
    1 ≤ 3 * (‖p‖^2 + ‖q‖^2 + ‖r‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (p+q) r).trans
    (add_le_add (norm_add_le p q) (le_refl ‖r‖))) 2
  rw [he] at h
  linarith only [h,sq_nonneg (‖p‖-‖q‖),sq_nonneg (‖p‖-‖r‖),sq_nonneg (‖q‖-‖r‖)]

theorem link (u : Fin 7 → V3) (a b c : Fin 9)
    (hs : ∀ i, factors a i + factors b i - factors c i = if i = 6 then 1 else 0) :
    combination u a + combination u b - combination u c = u 6 := by
  unfold combination
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [← add_smul, ← sub_smul, ← Int.cast_add, ← Int.cast_sub,hs]
  simp

theorem link057 (u : Fin 7 → V3) :
    combination u 0 + combination u 5 - combination u 7 = u 6 :=
  link u _ _ _ (by decide +kernel)

theorem link234 (u : Fin 7 → V3) :
    combination u 2 + combination u 3 - combination u 4 = u 6 :=
  link u _ _ _ (by decide +kernel)

def Low (w : Fin 9 → ℝ) (i j : Fin 9) : Prop :=
  (w i ≤ w 0 ∧ w i ≤ w 5 ∧ w i ≤ w 7) ∧ (w j ≤ w 2 ∧ w j ≤ w 3 ∧ w j ≤ w 4)

theorem pick (w : Fin 9 → ℝ) (a b c : Fin 9) :
    ∃ i, (i = a ∨ i = b ∨ i = c) ∧ (w i ≤ w a ∧ w i ≤ w b ∧ w i ≤ w c) := by
  rcases le_total (w a) (w b) with hab | hba
  · rcases le_total (w a) (w c) with hac | hca
    · exact ⟨a,Or.inl rfl,le_rfl,hab,hac⟩
    · exact ⟨c,Or.inr (Or.inr rfl),hca,hca.trans hab,le_rfl⟩
  · rcases le_total (w b) (w c) with hbc | hcb
    · exact ⟨b,Or.inr (Or.inl rfl),hba,le_rfl,hbc⟩
    · exact ⟨c,Or.inr (Or.inr rfl),hcb.trans hba,hcb,le_rfl⟩

theorem Expansion.loss (h : Expansion x w) {i j : Fin 9} (hl : Low w i j) :
    2 / 3 * (w i + w j) ≤ originalBudget x := by
  obtain ⟨u,hu⟩ := directions_exist x
  have hb := h.frame hu
  rw [penalty,sum9] at hb
  have hf := triple (combination u 0) (combination u 5) (combination u 7)
    (by rw [link057,hu.unit])
  have hg := triple (combination u 2) (combination u 3) (combination u 4)
    (by rw [link234,hu.unit])
  linarith only [hb, mul_le_mul_of_nonneg_left hf (h.pos i), mul_le_mul_of_nonneg_left hg (h.pos j),
    mul_le_mul_of_nonneg_right hl.1.1 (sq_nonneg ‖combination u 0‖),
    mul_le_mul_of_nonneg_right hl.1.2.1 (sq_nonneg ‖combination u 5‖),
    mul_le_mul_of_nonneg_right hl.1.2.2 (sq_nonneg ‖combination u 7‖),
    mul_le_mul_of_nonneg_right hl.2.1 (sq_nonneg ‖combination u 2‖),
    mul_le_mul_of_nonneg_right hl.2.2.1 (sq_nonneg ‖combination u 3‖),
    mul_le_mul_of_nonneg_right hl.2.2.2 (sq_nonneg ‖combination u 4‖),
    mul_nonneg (h.pos 1) (sq_nonneg ‖combination u 1‖),
    mul_nonneg (h.pos 6) (sq_nonneg ‖combination u 6‖),
    mul_nonneg (h.pos 8) (sq_nonneg ‖combination u 8‖)]

theorem Expansion.score (h : Expansion x w) {i j : Fin 9} (hl : Low w i j)
    (he : 13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * (w i + w j)) :
    normSum x < R 7 := by
  have hb := h.loss hl
  unfold originalBudget at hb
  apply lt_of_lt_of_le _ benchmark_le_R
  by_contra! ht
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ht) 2
  linarith only [h.total_trace,he,hb,hs,h.pos i,h.pos j]

end

end QubitSettings.Seven.Census.Thirteen.OffsetPair
