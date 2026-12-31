import QubitMeasurements.Seven.CubeWinnerTrace

/-! The weighted frame estimate on the closed face, with no exact-support premise. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

open SplitFrame (rays correction correction_square corrected_sum
  mixedTable sum9 combination)

open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq base scaled_sum)

theorem Expansion.parts (h : Expansion x w) :
    axSq x + bodySq x + 2 * (base w + SplitFrame.charge w) = 1 := by
  have ht := h.total_trace
  rw [SplitPair.sum7,SplitFrame.mass,sum9] at ht
  unfold axSq bodySq base SplitFrame.charge
  linarith only [ht]

theorem Expansion.bodies (h : Expansion x w) : 2 * base w ≤ bodySq x := by
  have he := sq_nonneg ‖x 0 + x 2 - x 4 + x 6‖
  have e := h.entries
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,e.g02,e.g04,
    e.g06,e.g24,e.g26,e.g46] at he
  unfold bodySq base
  linarith only [he]

theorem Expansion.weighted (h : Expansion x w) {u : Fin 7 → V3} (hu : Directions x u) :
    (2 * ax x + √3 * body x)^2 / 3 + SplitFrame.penalty w (scaled u) ≤
      4 * axSq x + 3 * bodySq x + 10 * base w + 11 * SplitFrame.charge w := by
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

theorem Expansion.frame_bound (h : Expansion x w) :
    (2 * ax x + √3 * body x)^2 / 3 ≤ 4 * axSq x + 3 * bodySq x + 10 * base w := by
  obtain ⟨u,hu⟩ := directions_exist x
  have he := h.weighted hu
  rw [h.charge_zero] at he
  have hp : 0 ≤ SplitFrame.penalty w (scaled u) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (h.pos a) (sq_nonneg _)
  linarith only [he,hp]

end

end QubitSettings.Seven.Census.CubeWinner
