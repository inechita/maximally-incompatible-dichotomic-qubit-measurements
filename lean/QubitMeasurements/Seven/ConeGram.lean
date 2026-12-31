import QubitMeasurements.Seven.Interpolation

/-!
# Recovering Gram data from the normalized slack vector

Maley, Appendix I. One word per antipodal pair gives 64 rows. The
coefficient of an off-diagonal sign character occurs twice in the
quadratic form, whereas each diagonal contributes to the constant once.
-/

namespace QubitSettings.Seven.Census.Cone

open Interpolation

local notation "W" => Fin 64
local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- Off the diagonal, this gives the corresponding Gram entry. -/
noncomputable def off (q : W → ℝ) (i j : Fin 7) : ℝ :=
  -(∑ t, q t * (feature t i j : ℝ)) / 128

/-- Ray coefficients pass unchanged to the off-diagonal entries. -/
theorem off_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (r : ι → W → ℝ) (i j : Fin 7) :
    off (fun t => ∑ k, c k * r k t) i j = ∑ k, c k * off (r k) i j := by
  simp only [off, Finset.sum_mul, mul_assoc, ← mul_div_assoc, mul_neg, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- Index zero denotes the constant. The remaining columns occur in the
lexicographic order used in the chamber interpolation matrix. -/
private def pairIndex (i j : Fin 7) : Fin 22 :=
  let a := min i.val j.val
  if i = j then 0 else Fin.ofNat 22 (a * (11 - a) / 2 + max i.val j.val)

private theorem pairIndex_zero : ∀ i j, pairIndex i j = 0 ↔ i = j := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem pairIndex_eq : ∀ i j k l, i ≠ j →
    (pairIndex k l = pairIndex i j ↔ (k = i ∧ l = j) ∨ (k = j ∧ l = i)) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem pairIndex_feature : ∀ t i j,
    feature t (pairs (pairIndex i j)).1 (pairs (pairIndex i j)).2 = feature t i j := by
  decide +kernel

private theorem column (t : W) (i j : Fin 7) :
    V t (pairIndex i j) = (feature t i j : ℝ) := by
  simp only [V, Matrix.of_apply, pairIndex_feature]

private theorem dot (k l : Fin 22) :
    (∑ t, V t k * V t l) = if k = l then 64 else 0 := by
  have h := congrArg (fun M : Matrix (Fin 22) (Fin 22) ℝ => M k l) orthogonal
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_ite] using h

private theorem feature_sum (i j : Fin 7) :
    (∑ t, (feature t i j : ℝ)) = if i = j then 64 else 0 := by
  simpa only [column, constant, mul_one, pairIndex_zero] using dot (pairIndex i j) 0

private theorem cross {i j : Fin 7} (h : i ≠ j) (k l : Fin 7) :
    (∑ t, (feature t k l : ℝ) * (feature t i j : ℝ)) =
      (if k = i then if l = j then 64 else 0 else 0) +
      (if k = j then if l = i then 64 else 0 else 0) := by
  have hd := dot (pairIndex k l) (pairIndex i j)
  simp only [column, pairIndex_eq i j k l h] at hd
  rw [hd]
  by_cases hki : k = i
  · subst k
    simp [h]
  by_cases hkj : k = j
  · subst k
    simp [Ne.symm h]
  simp [hki, hkj]

private theorem moment (c : ℝ) (G : Fin 7 → Fin 7 → ℝ) (f : W → ℝ) :
    ∑ t, form c G t * f t =
      c * ∑ t, f t - ∑ k, ∑ l, (∑ t, (feature t k l : ℝ) * f t) * G k l := by
  simp only [form, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  apply congrArg ((∑ t, c * f t) - ·)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun t _ => mul_right_comm _ _ _

theorem off_deficit (x : Fin 7 → V3) {i j : Fin 7} (h : i ≠ j) :
    off (Slack.deficit x) i j = inner ℝ (x i) (x j) := by
  rw [off, deficit_form, moment]
  simp [feature_sum, h, cross h, add_mul, Finset.sum_add_distrib, ite_mul]
  rw [real_inner_comm (x j) (x i)]
  ring

theorem trace_deficit (x : Fin 7 → V3) :
    ∑ i, ‖x i‖ ^ 2 = 1 - (∑ t, Slack.deficit x t) / 64 := by
  have h := moment 1 (fun i j => inner ℝ (x i) (x j)) (fun _ => 1)
  simp [feature_sum, ite_mul, ← Finset.mul_sum] at h
  rw [deficit_form]
  linarith only [h]

end QubitSettings.Seven.Census.Cone
