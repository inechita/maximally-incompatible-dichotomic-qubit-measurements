import QubitMeasurements.Seven.FifteenBodyData

/-! Weighted frame comparison for the closed type II omission. -/

namespace QubitSettings.Seven.Census.FifteenBody

open Thirteen
open SixContacts A4
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Idx → ℝ}

def correction (w : Idx → ℝ) (i j : Idx) := ∑ a, w a * (mixedTable a i j : ℝ)

theorem correction_nonneg (w : Idx → ℝ) (hw : ∀ a, 0 ≤ w a) (u : Idx → V3) :
    0 ≤ ∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j) := by
  have hs :
      (∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j)) =
      ∑ a, w a * ‖∑ i, (factors a i : ℝ) • u i‖^2 := by
    simp only [correction,Finset.sum_mul]
    have swap (i : Idx) :
        (∑ j, ∑ a, w a * (mixedTable a i j : ℝ) * inner ℝ (u i) (u j)) =
        ∑ a, ∑ j, w a * (mixedTable a i j : ℝ) * inner ℝ (u i) (u j) :=
      Finset.sum_comm
    simp_rw [swap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum,
      mixedTable,Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hs]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)

theorem corrected_sum (w : Idx → ℝ) :
    ∑ i, correction w i i * (size i : ℝ) = 10 * (∑ a, w a) - w 4 := by
  have hd : ∀ a, ∑ i, mixedTable a i i * size i =
      (![10,10,10,10,9,10,10] : Idx → ℤ) a := by decide +kernel
  unfold correction
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum,← Int.cast_mul,← Int.cast_sum,hd]
  rw [SplitPair.sum7,SplitPair.sum7]
  change w 0 * ((10 : ℤ) : ℝ) +
    w 1 * ((10 : ℤ) : ℝ) +
    w 2 * ((10 : ℤ) : ℝ) +
    w 3 * ((10 : ℤ) : ℝ) +
    w 4 * ((9 : ℤ) : ℝ) +
    w 5 * ((10 : ℤ) : ℝ) +
    w 6 * ((10 : ℤ) : ℝ) = _
  push_cast
  ring

theorem Expansion.parts (h : Expansion x w) :
    axSq x + bodySq x + 2 * (∑ a, w a) = 1 := by
  have ht := h.trace
  rw [SplitPair.sum7] at ht
  unfold axSq bodySq
  linarith only [ht]

/-- The norm square of the common body sum is nonnegative. Each of
the ordinary triangles contributes one and the body-only triangle three. -/
theorem Expansion.bodies (h : Expansion x w) : 2 * (∑ a, w a) ≤ bodySq x := by
  have he := sq_nonneg ‖x 0 + x 2 - x 4 + x 6‖
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,
    h.offdiag (i := 0) (j := 2) (by decide), h.offdiag (i := 0) (j := 4) (by decide),
    h.offdiag (i := 0) (j := 6) (by decide), h.offdiag (i := 2) (j := 4) (by decide),
    h.offdiag (i := 2) (j := 6) (by decide), h.offdiag (i := 4) (j := 6) (by decide)] at he
  have hb : ∀ a, (1 : ℤ) ≤ mixedTable a 0 2 - mixedTable a 0 4 + mixedTable a 0 6 -
      mixedTable a 2 4 + mixedTable a 2 6 - mixedTable a 4 6 := by decide +kernel
  have hm (a : Idx) : (1 : ℝ) ≤ (mixedTable a 0 2 : ℝ) - (mixedTable a 0 4 : ℝ) +
      (mixedTable a 0 6 : ℝ) - (mixedTable a 2 4 : ℝ) + (mixedTable a 2 6 : ℝ) -
      (mixedTable a 4 6 : ℝ) := by exact_mod_cast hb a
  have hv := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => mul_le_mul_of_nonneg_left (hm a) (h.pos a))
  simp only [mul_one,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hv
  unfold bodySq
  linarith only [he,hv]

theorem Expansion.frame_bound (h : Expansion x w) :
    (2 * ax x + √3 * body x)^2 / 3 ≤
      4 * axSq x + 3 * bodySq x + 10 * (∑ a, w a) - w 4 := by
  obtain ⟨u,hu⟩ := directions_exist x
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
  rw [frame_square ht,corrected_sum] at hf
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
  linarith only [he,hf,hm,correction_nonneg w h.pos (scaled u)]

end

end QubitSettings.Seven.Census.FifteenBody
