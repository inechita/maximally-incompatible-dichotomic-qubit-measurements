import QubitMeasurements.Seven.SharedClosedGram

/-!
# Both sets of six signed receipts on the closed shared-pair face

Each inequality is derived from its original, kernel-checked A5 receipt.
The two shared principal weights can cover their charge jointly.
-/

namespace QubitSettings.Seven.Census.Thirteen.SharedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

set_option maxHeartbeats 1800000 in
theorem ClosedExpansion.linear (h : ClosedExpansion x w) {r : Receipt} (hr : r.Valid)
    (i : Fin 9) (k a b : ℤ)
    (hc : ∀ j, r.ceiling j = 10000 * k)
    (hf : ∀ j, r.floor j = 26106 * k - (if j = i then a else 0) -
      (if j = 1 then b else 0) - (if j = 6 then b else 0) - (if j = 7 then b else 0)) :
    13053 * (k : ℝ) * mass w ≤ 10000 * (k : ℝ) * (∑ j, ‖x j‖^2) +
      (a : ℝ) * w i + (b : ℝ) * charge w := by
  have he (j : Fin 9) :
      w j * (r.floor j : ℝ) = w j * (26106 * (k : ℝ)) -
        (if j = i then w j * (a : ℝ) else 0) -
        (if j = 1 then w j * (b : ℝ) else 0) -
        (if j = 6 then w j * (b : ℝ) else 0) -
        (if j = 7 then w j * (b : ℝ) else 0) := by
    rw [hf]
    split_ifs <;> push_cast <;> ring
  have hh := h.receipt_bound hr
  simp only [he,hc,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
  rw [← Finset.sum_mul,← Finset.mul_sum] at hh
  push_cast at hh
  unfold mass charge
  linarith only [hh]

theorem ClosedExpansion.cut0_bound (h : ClosedExpansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 0 := by
  have hq := h.linear cut0_valid 0 25 384200 (0) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq]

theorem ClosedExpansion.cut2_bound (h : ClosedExpansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 2 := by
  have hq := h.linear cut2_valid 2 4 61472 (0) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq]

theorem ClosedExpansion.cut3_bound (h : ClosedExpansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 3 := by
  have hq := h.linear cut3_valid 3 25 384200 (0) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq]

theorem ClosedExpansion.cut4_bound (h : ClosedExpansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 4 := by
  have hq := h.linear cut4_valid 4 25 384200 (0) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq]

theorem ClosedExpansion.cut5_bound (h : ClosedExpansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 5 := by
  have hq := h.linear cut5_valid 5 4 61472 (0) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq]

theorem ClosedExpansion.cut8_bound (h : ClosedExpansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 8 := by
  have hq := h.linear cut8_valid 8 4 61472 (0) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq]

theorem ClosedExpansion.cut (h : ClosedExpansion x w) (j : Fin 9) (hj : j ∈ core) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w j := by
  simp only [core,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.cut0_bound
  · exact h.cut2_bound
  · exact h.cut3_bound
  · exact h.cut4_bound
  · exact h.cut5_bound
  · exact h.cut8_bound

theorem ClosedExpansion.full_charge (h : ClosedExpansion x w) (ha : benchmark ≤ normSum x) :
    Floor w (charge w) := by
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image core w (by decide)
  have hl : Floor w (w j) :=
    ⟨hmin 0 (by decide),
     hmin 2 (by decide),
     hmin 3 (by decide),
     hmin 4 (by decide),
     hmin 5 (by decide),
     hmin 8 (by decide)⟩
  have hd : charge w < w j :=
    lt_of_not_ge fun he => (h.score (h.pos j) he hl (h.cut j hj)).not_ge ha
  exact ⟨hd.le.trans hl.m0,
         hd.le.trans hl.m2,
         hd.le.trans hl.m3,
         hd.le.trans hl.m4,
         hd.le.trans hl.m5,
         hd.le.trans hl.m8⟩

theorem ClosedExpansion.far0_bound (h : ClosedExpansion x w) (hle : 5 * w 0 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far0_valid 0 25 319340 (992) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.far2_bound (h : ClosedExpansion x w) (hle : 5 * w 2 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far2_valid 2 25 287410 (39308) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.far3_bound (h : ClosedExpansion x w) (hle : 5 * w 3 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far3_valid 3 4 57410 (-7420) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.far4_bound (h : ClosedExpansion x w) (hle : 5 * w 4 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far4_valid 4 25 320465 (-358) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.far5_bound (h : ClosedExpansion x w) (hle : 5 * w 5 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far5_valid 5 4 68285 (-20470) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.far8_bound (h : ClosedExpansion x w) (hle : 5 * w 8 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far8_valid 8 4 68260 (-20440) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.rich (h : ClosedExpansion x w) (ha : benchmark ≤ normSum x) : Rich w := by
  have hc := h.full_charge ha
  have hp : 0 ≤ charge w := add_nonneg (add_nonneg (h.pos 1) (h.pos 6)) (h.pos 7)
  constructor
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far0_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far2_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far3_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far4_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far5_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far8_bound e.le)).not_ge ha

end

end QubitSettings.Seven.Census.Thirteen.SharedPair
