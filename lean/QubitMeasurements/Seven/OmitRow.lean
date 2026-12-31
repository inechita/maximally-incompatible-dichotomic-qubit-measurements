import QubitMeasurements.Seven.OmitBounds

/-! A weighted row test for three-dimensional projections. Strict row dominance would give a nonzero fourth minor. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

theorem weak_row (M : Matrix (Fin 4) (Fin 4) ℝ) (h : M.det = 0) :
    ∃ i, |M i i| ≤ ∑ j ∈ Finset.univ.erase i, |M i j| := by
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  have hp : 0 < |x i| := by
    by_contra! hn
    exact hx (funext fun j => abs_nonpos_iff.mp ((hi j (Finset.mem_univ j)).trans hn))
  have hr : ∑ j ∈ Finset.univ.erase i, M i j * x j = -(M i i * x i) := by
    have hv := congrFun he i
    rw [Matrix.mulVec,dotProduct,Pi.zero_apply] at hv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hv
    linarith
  refine ⟨i,le_of_mul_le_mul_right ?_ hp⟩
  rw [← abs_mul,← abs_neg,← hr,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hi _ (Finset.mem_univ _)) (abs_nonneg _)

set_option maxHeartbeats 500000 in
theorem project_four {A B C V : V3} {t e r : ℝ} (ht : 0 ≤ t)
    (ha : 2*t*e+r < t*‖A‖^2) (hb : 2*t*e+r < t*‖B‖^2) (hc : 2*t*e+r < t*‖C‖^2)
    (hab : |inner ℝ A B| ≤ e) (hbc : |inner ℝ B C| ≤ e) (hca : |inner ℝ C A| ≤ e)
    (h1 : |inner ℝ A V| ≤ r) (h2 : |inner ℝ B V| ≤ r) (h3 : |inner ℝ C V| ≤ r) :
    ‖V‖^2 ≤ 3*t*r := by
  obtain ⟨i,hi⟩ := weak_row _ (cross_minor_zero ![A,B,C,V] ![t • A,t • B,t • C,V])
  have hx := mul_le_mul_of_nonneg_left hab ht
  have hy := mul_le_mul_of_nonneg_left hbc ht
  have hz := mul_le_mul_of_nonneg_left hca ht
  have hv := mul_le_mul_of_nonneg_left h1 ht
  have hw := mul_le_mul_of_nonneg_left h2 ht
  have hu := mul_le_mul_of_nonneg_left h3 ht
  have hh := Finset.sum_erase_add Finset.univ (fun j =>
    |inner ℝ (![A,B,C,V] i) (![t • A,t • B,t • C,V] j)|) (Finset.mem_univ i)
  have hs := add_le_add_left hi (|inner ℝ (![A,B,C,V] i) (![t • A,t • B,t • C,V] i)|)
  change _ ≤ (∑ j ∈ Finset.univ.erase i, |inner ℝ (![A,B,C,V] i)
    (![t • A,t • B,t • C,V] j)|) + _ at hs
  rw [hh] at hs
  fin_cases i <;>
    simp [Fin.sum_univ_succ,real_inner_smul_right,abs_mul,abs_of_nonneg ht,
      real_inner_comm A B,real_inner_comm B C,real_inner_comm C A,
      real_inner_comm A V,real_inner_comm B V,real_inner_comm C V] at hs <;>
    linarith

end

end QubitSettings.Seven.Census.Thirteen.Omissions
