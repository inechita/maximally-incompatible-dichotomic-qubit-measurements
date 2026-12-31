import QubitMeasurements.Seven.TenthFrameLift

/-! Turn an upper linear bound on the diagonal into a strict score comparison. A tie must violate every such bound. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {r : Fin 7 → ℝ}

def tangentSum (q r : Fin 7 → ℝ) := ∑ i, (q i + 10000 * r i / q i)

theorem tangent_bound {q : Fin 7 → ℝ} (hq : ∀ i, 0 < q i) (x : Fin 7 → V3) :
    200 * normSum x ≤ tangentSum q (squares x) := by
  unfold tangentSum normSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ (hq i)]
  unfold squares
  linarith only [sq_nonneg (q i - 100 * ‖x i‖)]

theorem Expansion.tangent_bound (h : Expansion x w) (hr : Root w r)
    {q : Fin 7 → ℝ} (hq : ∀ i, 0 < q i) (ht : tangentSum q r ≤ 47767 / 125) :
    normSum x < benchmark := by
  rw [h.root_iff.mp hr] at ht
  have he : 200 * normSum x ≤ 47767 / 125 := (QubitSettings.Seven.Census.Thirteen.TenthFrame.tangent_bound hq x).trans ht
  linarith only [he,benchmark_lower]

def prices : Fin 7 → ℝ := ![29,28,39,15,32,32,15]

theorem prices_positive (i : Fin 7) : 0 < prices i := by
  fin_cases i <;> norm_num [prices]

def OutsideCut (r : Fin 7 → ℝ) := 47767 / 125 < tangentSum prices r

theorem Expansion.outside_cut (h : Expansion x w) (hr : Root w r) (ho : normSum x = R 7) :
    OutsideCut r := by
  unfold OutsideCut
  by_contra hn
  exact (h.tangent_bound hr prices_positive (le_of_not_gt hn)).not_ge (benchmark_le_R.trans ho.ge)

theorem Expansion.exclude_cut (h : Expansion x w) (hr : Root w r)
    (hc : ¬ OutsideCut r) : normSum x < R 7 :=
  (h.tangent_bound hr prices_positive (le_of_not_gt hc)).trans_le benchmark_le_R

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
