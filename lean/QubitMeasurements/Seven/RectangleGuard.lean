import QubitMeasurements.Seven.RectangleArea

/-! A coefficient-free closed region. For small w₃ bound the squared pair area, and for large w₃ use the two-length Cauchy bound. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def Region (x : Fin 7 → V3) :=
  1/10 ≤ baseSq x ∧ widthSq x ≤ 121/500 ∧ firstFive x ≤ 1347/1000

theorem area_endpoint {q M z u : ℝ} (hq : 1/10 ≤ q) (hM : M ≤ 121/500)
    (hz : 0 ≤ z) (ht : z ≤ 21/500) (hu : 749/10000 ≤ u) :
    4*z^2*M < q*u*(u+4*z) := by
  have ha : 4*z^2*M ≤ 4*(21/500)*z*(121/500) := by
    have hx := mul_le_mul_of_nonneg_right ht hz
    linarith only [hx,mul_le_mul_of_nonneg_left hM (sq_nonneg z)]
  have hb : 4*(21/500)*z*(121/500) < (1/10)*(749/10000)*(749/10000+4*z) := by
    linarith only [ht]
  have hp := (show (0:ℝ)<749/10000 by norm_num).trans_le hu
  exact ha.trans_lt (hb.trans_le (mul_le_mul
    (mul_le_mul hq hu (by norm_num) (by linarith only [hq]))
    (add_le_add hu (le_refl _)) (by positivity) (by have := (show 0 < q by linarith); positivity)))

theorem Input.in_region (h : Input x w) (hr : Region x) : normSum x < benchmark := by
  obtain ⟨hq,hM,hf⟩ := hr
  have ht : 563/1000 ≤ room x := by
    unfold room benchmark
    linarith only [sqrt_lower,hf]
  have hu : 0 < room x := by linarith only [ht]
  have hu2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 563/1000) ht 2
  have hd : 749/10000 ≤ delta x := by
    unfold delta
    linarith only [hu2,hM]
  rcases le_or_gt (w 3) (21/500) with hz|hz
  · exact h.pair_pass ⟨hu,by linarith only [hd],
      area_endpoint hq hM h.positive.2.1.le hz hd⟩
  · unfold widthSq axis at hM
    rw [norm_add_sq_real,h.gram.g56] at hM
    have hs : (‖x 5‖+‖x 6‖)^2 < room x^2 := by
      linarith only [hM,hz,hu2,sq_nonneg (‖x 5‖-‖x 6‖)]
    have hy := lt_of_not_ge fun hv => hs.not_ge (pow_le_pow_left₀ hu.le hv 2)
    unfold room firstFive pairSum at hy
    simp [normSum,Fin.sum_univ_succ]
    linarith only [hy]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
