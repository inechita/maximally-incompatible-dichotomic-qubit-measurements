import QubitMeasurements.Seven.AcuteFrameFar

/-! Recheck the weighted trace and body constraint in the native A22 chart with the earlier axis scaling. -/

namespace QubitSettings.Seven.Census.Thirteen.AcuteFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}


open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq base scaled_sum)

theorem Expansion.parts (h : Expansion x w) :
    axSq x + bodySq x + 2 * (base w + charge w) = 1 := by
  have ht := h.total_trace
  rw [SplitPair.sum7,mass,sum9] at ht
  unfold axSq bodySq base charge
  linarith only [ht]

theorem Expansion.bodies (h : Expansion x w) : 2 * base w ≤ bodySq x := by
  have he := sq_nonneg ‖x 0 + x 2 - x 4 + x 6‖
  have e := h.entries
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,e.g02,e.g04,
    e.g06,e.g24,e.g26,e.g46] at he
  unfold bodySq base
  linarith only [he]

theorem corrected_sum (w : Fin 9 → ℝ) :
    ∑ i, correction w i i * (size i : ℝ) = 10 * base w + 11 * charge w := by
  have hd : ∀ a, ∑ i, mixedTable a i i * size i =
      (![10,11,10,10,10,10,11,11,10] : Fin 9 → ℤ) a := by decide +kernel
  unfold correction
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum,← Int.cast_mul,← Int.cast_sum,hd]
  rw [sum9,base,charge]
  change w 0 * ((10 : ℤ) : ℝ) +
    w 1 * ((11 : ℤ) : ℝ) +
    w 2 * ((10 : ℤ) : ℝ) +
    w 3 * ((10 : ℤ) : ℝ) +
    w 4 * ((10 : ℤ) : ℝ) +
    w 5 * ((10 : ℤ) : ℝ) +
    w 6 * ((11 : ℤ) : ℝ) +
    w 7 * ((11 : ℤ) : ℝ) +
    w 8 * ((10 : ℤ) : ℝ) = _
  push_cast
  ring

theorem Expansion.weighted (h : Expansion x w) {u : Fin 7 → V3} (hu : Directions x u) :
    (2 * ax x + √3 * body x)^2 / 3 + penalty w (scaled u) ≤
      4 * axSq x + 3 * bodySq x + 10 * base w + 11 * charge w := by
  have ht : Directions (scaled x) u := by
    refine ⟨hu.unit,fun i => ?_⟩
    rw [scaled_norm,mul_smul,← hu.along i]
    rfl
  have hf :
      (∑ i, ∑ j, inner ℝ (scaled x i) (scaled x j) * inner ℝ (u i) (u j)) +
      (∑ i, ∑ j, correction w i j * inner ℝ (scaled u i) (scaled u j)) =
      (∑ i, (size i : ℝ) * ‖x i‖^2) + ∑ i, correction w i i * (size i : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
        hu.unit i,scaled_unit hu,scaled_norm,mul_pow,scale_sq]
      ring
    · intro j _ hj
      simp only [scaled,real_inner_smul_left,real_inner_smul_right,h.offdiag hj.symm,correction]
      ring
    · simp
  rw [frame_square ht,correction_square,corrected_sum] at hf
  have he := error_nonneg (scaled x) u
  rw [trace_free ht,scaled_sum] at he
  have hm : (∑ i, (size i : ℝ) * ‖x i‖^2) = 4 * axSq x + 3 * bodySq x := by
    rw [SplitPair.sum7,axSq,bodySq]
    change ((3 : ℤ) : ℝ) * ‖x 0‖^2 +
      ((4 : ℤ) : ℝ) * ‖x 1‖^2 +
      ((3 : ℤ) : ℝ) * ‖x 2‖^2 +
      ((4 : ℤ) : ℝ) * ‖x 3‖^2 +
      ((3 : ℤ) : ℝ) * ‖x 4‖^2 +
      ((4 : ℤ) : ℝ) * ‖x 5‖^2 +
      ((3 : ℤ) : ℝ) * ‖x 6‖^2 = _
    push_cast
    ring
  linarith only [hf,he,hm]

end

end QubitSettings.Seven.Census.Thirteen.AcuteFrame
