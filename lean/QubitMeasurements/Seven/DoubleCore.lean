import QubitMeasurements.Seven.DoubleBox

/-! A closed box near the competitive maximum of the separate bounds. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def Core (a d n : ℝ) : Prop :=
  (2995/10000 ≤ a ∧ a ≤ 3005/10000) ∧
  (6095/10000 ≤ d ∧ d ≤ 6105/10000) ∧
  (5995/10000 ≤ n ∧ n ≤ 6005/10000)

set_option maxHeartbeats 800000 in
theorem outside {a d n : ℝ} (x : Trial a d n) : ¬ Core a d n := by
  rintro ⟨⟨ha,ha'⟩,⟨hd,hd'⟩,⟨hn,hn'⟩⟩
  have a0 : 0 ≤ a := by linarith
  have d0 : 0 ≤ d := by linarith
  have n0 : 0 ≤ n := by linarith
  have C : 79201/100000 ≤ co d := co_lower d0 hd' (by norm_num)
  have B : co d ≤ 79279/100000 := co_upper (by norm_num) hd (by norm_num) (by norm_num)
  have v : co n ≤ 80038/100000 := co_upper (by norm_num) hn (by norm_num) (by norm_num)
  have M : 104388/100000 ≤ hyp 1 a := by
    unfold hyp
    exact Real.le_sqrt_of_sq_le (by linarith only [pow_le_pow_left₀ (by norm_num) ha 2])
  have m : pivotLen d n ≤ 26914/100000 := by
    unfold pivotLen
    linarith only [mul_le_mul B v (Real.sqrt_nonneg _) (by norm_num),
      mul_le_mul hd hn (by norm_num) d0]
  have T : 37009/100000 ≤ gap a n :=
    gap_lower ha' (by norm_num) hn a0 (by norm_num) (by norm_num)
  have U : 37905/100000 ≤ gap a d :=
    gap_lower ha' (by norm_num) hd a0 (by norm_num) (by norm_num)
  have t : gap a n ≤ 37155/100000 :=
    gap_upper ha n0 hn' (by norm_num) (by norm_num) (by norm_num)
  have u : gap a d ≤ 38051/100000 :=
    gap_upper ha d0 hd' (by norm_num) (by norm_num) (by norm_num)
  have q : gap (co d) d ≤ 20799/100000 :=
    gap_upper C d0 hd' (by norm_num) (by norm_num) (by norm_num)
  have f : gap (co d) a ≤ 5510/100000 :=
    gap_upper C a0 ha' (by norm_num) (by norm_num) (by norm_num)
  have F : edge (co d) a ≤ 30551/100000 :=
    edge_bound a0 ha' f (by norm_num) (by norm_num)
  have G : edge a n ≤ 70616/100000 :=
    edge_bound n0 hn' t (by norm_num) (by norm_num)
  have H : edge a d ≤ 71938/100000 :=
    edge_bound d0 hd' u (by norm_num) (by norm_num)
  exact price_test x M ha m F G H T U u q (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [cut])

end

end QubitSettings.Seven.Census.Thirteen.Doubled
