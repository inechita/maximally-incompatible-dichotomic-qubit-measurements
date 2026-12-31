import QubitMeasurements.Seven.AcuteFrameChecker

/-! Keep the nonnegative quadratic correction in the rank-three frame estimate. -/

namespace QubitSettings.Seven.Census.Thirteen.AcuteFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def combination (u : Fin 7 → V3) (a : Fin 9) : V3 := ∑ i, (factors a i : ℝ) • u i

def penalty (w : Fin 9 → ℝ) (u : Fin 7 → V3) : ℝ :=
  ∑ a, w a * ‖combination u a‖^2

def correction (w : Fin 9 → ℝ) (i j : Fin 7) : ℝ :=
  ∑ a, w a * (mixedTable a i j : ℝ)

theorem correction_trace (w : Fin 9 → ℝ) :
    ∑ i, correction w i i = 3 * ∑ a, w a := by
  have hdiag : ∀ a, ∑ i, mixedTable a i i = 3 := by decide +kernel
  unfold correction
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, ← Int.cast_sum, hdiag]
  push_cast
  ring

theorem correction_square (w : Fin 9 → ℝ) (u : Fin 7 → V3) :
    (∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j)) = penalty w u := by
  simp only [correction,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 7)) (t := Finset.univ (α := Fin 9))]
  unfold penalty
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold combination
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum,
    mixedTable,Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Expansion.frame (h : Expansion x w) {u : Fin 7 → V3} (hu : Directions x u) :
    2 * penalty w u ≤ originalBudget x := by
  have hf :
      (∑ i, ∑ j, inner ℝ (x i) (x j) * inner ℝ (u i) (u j)) +
      (∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j)) =
        (∑ i, ‖x i‖^2) + ∑ i, correction w i i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp [hu.unit]
    · intro j _ hj
      simp [h.offdiag hj.symm,correction]
    · simp
  rw [frame_square hu,correction_square,correction_trace] at hf
  have he := error_nonneg x u
  rw [trace_free hu] at he
  have ht := h.total_trace
  unfold mass at ht
  unfold originalBudget
  linarith only [he,ht,hf]

end

end QubitSettings.Seven.Census.Thirteen.AcuteFrame
