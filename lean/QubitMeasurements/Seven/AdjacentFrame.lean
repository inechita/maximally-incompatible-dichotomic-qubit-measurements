import QubitMeasurements.Seven.AdjacentData

/-! The seventh triangle has two oppositely oriented body positions. Its weight enters the body estimate with a minus sign. -/

namespace QubitSettings.Seven.Census.Fourteen.Adjacent

open Thirteen
open SixContacts A4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 8 → ℝ}

open MarkedPair (ax body axSq bodySq scale scaled size scaled_norm scaled_unit scale_sq scaled_sum)

def base (w : Fin 8 → ℝ) : ℝ := w 0+w 1+w 2+w 3+w 4+w 5

theorem Expansion.parts (h : Expansion x w) :
    axSq x + bodySq x + 2 * (base w + w 6 + w 7) = 1 := by
  have ht := h.total_trace
  rw [SplitPair.sum7,mass,sum8] at ht
  unfold axSq bodySq base
  linarith only [ht]

theorem Expansion.bodies (h : Expansion x w) : 2 * (base w - w 6) ≤ bodySq x := by
  have e02 := h.offdiag (i := 0) (j := 2) (by decide)
  rw [sum8] at e02
  change _ = -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((1 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) + w 3 * (((0 : ℤ) : ℝ)) +
      w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) + w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ))) at e02
  have e04 := h.offdiag (i := 0) (j := 4) (by decide)
  rw [sum8] at e04
  change _ = -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) + w 3 * (((-1 : ℤ) : ℝ)) +
      w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) + w 6 * (((1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ))) at e04
  have e06 := h.offdiag (i := 0) (j := 6) (by decide)
  rw [sum8] at e06
  change _ = -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) + w 3 * (((0 : ℤ) : ℝ)) +
      w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((1 : ℤ) : ℝ)) + w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ))) at e06
  have e24 := h.offdiag (i := 2) (j := 4) (by decide)
  rw [sum8] at e24
  change _ = -(w 0 * (((-1 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) + w 3 * (((0 : ℤ) : ℝ)) +
      w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) + w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ))) at e24
  have e26 := h.offdiag (i := 2) (j := 6) (by decide)
  rw [sum8] at e26
  change _ = -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) + w 3 * (((0 : ℤ) : ℝ)) +
      w 4 * (((1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) + w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ))) at e26
  have e46 := h.offdiag (i := 4) (j := 6) (by decide)
  rw [sum8] at e46
  change _ = -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((-1 : ℤ) : ℝ)) + w 3 * (((0 : ℤ) : ℝ)) +
      w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) + w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ))) at e46
  have he := sq_nonneg ‖x 0 + x 2 - x 4 + x 6‖
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,
    e02,e04,e06,e24,e26,e46] at he
  unfold bodySq base
  norm_num at he
  linarith only [he]

def combination (u : Fin 7 → V3) (a : Fin 8) : V3 := ∑ i, (factors a i : ℝ) • u i

def penalty (w : Fin 8 → ℝ) (u : Fin 7 → V3) : ℝ :=
  ∑ a, w a * ‖combination u a‖^2

def correction (w : Fin 8 → ℝ) (i j : Fin 7) : ℝ :=
  ∑ a, w a * (mixedTable a i j : ℝ)

theorem correction_trace (w : Fin 8 → ℝ) :
    ∑ i, correction w i i = 3 * ∑ a, w a := by
  have hdiag : ∀ a, ∑ i, mixedTable a i i = 3 := by decide +kernel
  unfold correction
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, ← Int.cast_sum, hdiag]
  push_cast
  ring

theorem correction_square (w : Fin 8 → ℝ) (u : Fin 7 → V3) :
    (∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j)) = penalty w u := by
  simp only [correction,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 7)) (t := Finset.univ (α := Fin 8))]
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

theorem corrected_sum (w : Fin 8 → ℝ) :
    ∑ i, correction w i i * (size i : ℝ) = 10 * (base w + w 6) + 11 * w 7 := by
  have hd : ∀ a, ∑ i, mixedTable a i i * size i =
      (![10,10,10,10,10,10,10,11] : Fin 8 → ℤ) a := by decide +kernel
  unfold correction
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum,← Int.cast_mul,← Int.cast_sum,hd]
  rw [sum8,base]
  simp
  ring

theorem Expansion.weighted (h : Expansion x w) {u : Fin 7 → V3} (hu : Directions x u) :
    (2 * ax x + √3 * body x)^2 / 3 + penalty w (scaled u) ≤
      4 * axSq x + 3 * bodySq x + 10 * (base w + w 6) + 11 * w 7 := by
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

end QubitSettings.Seven.Census.Fourteen.Adjacent
