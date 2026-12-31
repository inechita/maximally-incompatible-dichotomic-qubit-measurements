import QubitMeasurements.Seven.TriplePairPull

/-! Trace and rank-three frame loss uniformly over the common forms. All coefficients can vanish individually. -/

namespace QubitSettings.Seven.Census.Thirteen.TriplePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4 Interpolation
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}


def total (w : Fin 11 → ℝ) := ∑ a, w a

def cost (u : Fin 7 → V3) (a : Fin 11) := ‖Twin.image (factors a) u‖^2

def loss (w : Fin 11 → ℝ) (u : Fin 7 → V3) := ∑ a, w a * cost u a

theorem diag_table : ∀ a, ∑ i, factors a i * factors a i = 3 := by decide +kernel

theorem all_table : ∀ a, ∑ i, ∑ j, factors a i * factors a j = 1 := by decide +kernel

theorem diag_sum (w : Fin 11 → ℝ) : ∑ i, gram w i i = 3 * total w := by
  unfold gram Twin.corr total
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  have he : (∑ i, (factors a i : ℝ) * factors a i) = 3 := by exact_mod_cast diag_table a
  rw [he,mul_comm]

theorem all_sum (w : Fin 11 → ℝ) : ∑ i, ∑ j, gram w i j = total w := by
  unfold gram Twin.corr total
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 7)) (t := Finset.univ (α := Fin 11))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hey (i : Fin 7) : (∑ j, w a * ((factors a i : ℝ) * factors a j)) =
      w a * (∑ j, (factors a i : ℝ) * factors a j) := (Finset.mul_sum ..).symm
  simp_rw [hey]
  rw [← Finset.mul_sum]
  have he : (∑ i, ∑ j, (factors a i : ℝ) * factors a j) = 1 := by exact_mod_cast all_table a
  rw [he,mul_one]

theorem Expansion.trace (h : Expansion x w) : (∑ i, ‖x i‖^2) + 2 * total w = 1 := by
  have he :
      (∑ i, ∑ j, inner ℝ (x i) (x j)) + (∑ i, ∑ j, gram w i j) =
      (∑ i, ‖x i‖^2) + ∑ i, gram w i i := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib,Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq]
    · intro j _ hj
      rw [h.entries _ _ hj.symm,neg_add_cancel]
    · simp
  have ht := h.tight
  rw [← real_inner_self_eq_norm_sq,sum_inner] at ht
  simp only [inner_sum] at ht
  rw [all_sum,diag_sum,ht] at he
  linarith only [he]

theorem cost_eq (u : Fin 7 → V3) (a : Fin 11) :
    cost u a = ∑ i, ∑ j, (factors a i : ℝ) * factors a j * inner ℝ (u i) (u j) := by
  unfold cost Twin.image
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]

theorem Expansion.frame (h : Expansion x w) {u : Fin 7 → V3} (hu : Directions x u) :
    2 * loss w u ≤ originalBudget x := by
  have ht : 1 - ‖∑ i, x i‖^2 = 0 := sub_eq_zero.mpr h.tight.symm
  have hb := Twin.trace_bound hu (gram w) 0 ht h.entries (by rw [all_sum,diag_sum,sub_zero])
  have hl : (∑ i, ∑ j, gram w i j * inner ℝ (u i) (u j)) = loss w u := by
    unfold gram Twin.corr loss
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 7)) (t := Finset.univ (α := Fin 11))]
    simp only [cost_eq,Finset.mul_sum,mul_assoc]
  rw [hl] at hb
  unfold originalBudget
  unfold Twin.allowance at hb
  linarith only [hb,error_nonneg x u]

theorem Expansion.score (h : Expansion x w) {u : Fin 7 → V3} (hu : Directions x u)
    (hq : 2611 * total w ≤ 1000 * (∑ i, ‖x i‖^2) + 4609 * loss w u) :
    normSum x < benchmark := by
  have hb := h.frame hu
  have hn : 0 ≤ loss w u := Finset.sum_nonneg fun a _ => mul_nonneg (h.pos _) (sq_nonneg _)
  unfold originalBudget at hb
  by_contra! ha
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ha) 2
  linarith only [h.trace,hb,hq,hn,hs]

end

end QubitSettings.Seven.Census.Thirteen.TriplePair
