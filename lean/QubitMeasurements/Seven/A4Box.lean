import QubitMeasurements.Seven.A4Coupled

/-!
# Strict length bounds at the benchmark

Supporting quadratics at rational centers give the endpoints directly,
without numerical square roots or a search over intervals.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

theorem benchmark_lower : (47767 / 25000 : ℝ) < benchmark := by
  unfold benchmark
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem scatter (x : Fin 7 → V3) (z : ℝ)
    (hb : 0 ≤ originalBudget x) :
    ∑ i, (‖x i‖ - z) ^ 2 ≤ 3 - 2 / 3 * (normSum x) ^ 2 - 2 * z * normSum x + 7 * z ^ 2 := by
  have h (i : Fin 7) : (‖x i‖ - z) ^ 2 = ‖x i‖ ^ 2 - 2 * z * ‖x i‖ + z ^ 2 := by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold originalBudget normSum at *
  linarith only [hb]

theorem single_box (a L : ℝ) (hl : 47767 / 25000 < L)
    (h : ∀ z : ℝ, (a - z) ^ 2 ≤ 3 - 2 / 3 * L ^ 2 - 2 * z * L + 7 * z ^ 2) :
    77 / 1000 < a ∧ a < 47 / 100 := by
  have hq := sq_nonneg (L - 47767 / 25000)
  constructor
  · linarith only [hl, hq, h (306 / 1000), sq_nonneg (a - 77 / 1000)]
  · linarith only [hl, hq, h (240 / 1000), sq_nonneg (a - 47 / 100)]

theorem pair_box (a b L : ℝ) (hl : 47767 / 25000 < L)
    (h : ∀ z : ℝ, (a - z) ^ 2 + (b - z) ^ 2 ≤ 3 - 2 / 3 * L ^ 2 - 2 * z * L + 7 * z ^ 2) :
    293 / 1000 < a + b ∧ a + b < 4 / 5 := by
  have hq := sq_nonneg (L - 47767 / 25000)
  constructor
  · linarith only [hl, hq, h (324 / 1000),
      sq_nonneg (a - 293 / 2000), sq_nonneg (b - 293 / 2000)]
  · linarith only [hl, hq, h (222 / 1000), sq_nonneg (a - 2 / 5), sq_nonneg (b - 2 / 5)]

theorem length_box {x : Fin 7 → V3} (hs : benchmark ≤ normSum x) (hb : 0 ≤ originalBudget x) :
    (∀ i, 77 / 1000 < ‖x i‖ ∧ ‖x i‖ < 47 / 100) ∧
    293 / 1000 < pairLength x ∧ pairLength x < 4 / 5 := by
  have hl := benchmark_lower.trans_le hs
  constructor
  · intro i
    refine single_box _ _ hl fun z => le_trans ?_ (scatter x z hb)
    exact Finset.single_le_sum (f := fun j => (‖x j‖ - z) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  · refine pair_box ‖x 0‖ ‖x 1‖ _ hl fun z => le_trans ?_ (scatter x z hb)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rw [← add_assoc]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end

end QubitSettings.Seven.Census.Thirteen.A4
