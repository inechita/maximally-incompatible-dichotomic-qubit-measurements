import QubitMeasurements.Seven.MarkedClosedGram

/-!
# Reusing the twelve marked-pair certificates on the closed face

Each receipt has a constant diagonal ceiling and a common floor, discounted
at one main index and at three charged indices. Their coefficients are signed.
The argument never divides by a generator weight.
-/

namespace QubitSettings.Seven.Census.Thirteen.MarkedPair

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
  have hq := h.linear cut2_valid 2 25 384200 (0) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq]

theorem ClosedExpansion.cut3_bound (h : ClosedExpansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 3 := by
  have hq := h.linear cut3_valid 3 1 15368 (0) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq]

theorem ClosedExpansion.cut4_bound (h : ClosedExpansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 4 := by
  have hq := h.linear cut4_valid 4 25 384200 (0) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq]

theorem ClosedExpansion.cut5_bound (h : ClosedExpansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 5 := by
  have hq := h.linear cut5_valid 5 1 15368 (0) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq]

theorem ClosedExpansion.cut8_bound (h : ClosedExpansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 8 := by
  have hq := h.linear cut8_valid 8 4 61472 (0) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq]

set_option maxHeartbeats 2000000 in
theorem ClosedExpansion.full_charge (h : ClosedExpansion x w) (ha : benchmark ≤ normSum x) :
    charge w ≤ reserve w := by
  have h0 : reserve w < w 0 := lt_of_not_ge fun e => (h.score (h.pos 0) e h.cut0_bound).not_ge ha
  have h2 : reserve w < w 2 := lt_of_not_ge fun e => (h.score (h.pos 2) e h.cut2_bound).not_ge ha
  have h3 : reserve w < w 3 := lt_of_not_ge fun e => (h.score (h.pos 3) e h.cut3_bound).not_ge ha
  have h4 : reserve w < w 4 := lt_of_not_ge fun e => (h.score (h.pos 4) e h.cut4_bound).not_ge ha
  have h5 : reserve w < w 5 := lt_of_not_ge fun e => (h.score (h.pos 5) e h.cut5_bound).not_ge ha
  have h8 : reserve w < w 8 := lt_of_not_ge fun e => (h.score (h.pos 8) e h.cut8_bound).not_ge ha
  have hp (i j k) : 0 ≤ least w i j k := le_min (h.pos i) (le_min (h.pos j) (h.pos k))
  have a := hp 0 5 7
  have b := hp 1 2 8
  have c := hp 4 6 3
  unfold reserve at h0 h2 h3 h4 h5 h8 ⊢
  have h7 : least w 0 5 7 = w 7 := by
    rcases min_choice (w 0) (min (w 5) (w 7)) with e|e
    · change least w 0 5 7 = w 0 at e
      linarith only [e,h0,b,c]
    rcases min_choice (w 5) (w 7) with f|f
    · have he : least w 0 5 7 = w 5 := e.trans f
      linarith only [he,h5,b,c]
    exact e.trans f
  have h1 : least w 1 2 8 = w 1 := by
    rcases min_choice (w 1) (min (w 2) (w 8)) with e|e
    · exact e
    rcases min_choice (w 2) (w 8) with f|f
    · have he : least w 1 2 8 = w 2 := e.trans f
      linarith only [he,h2,a,c]
    have he : least w 1 2 8 = w 8 := e.trans f
    linarith only [he,h8,a,c]
  have h6 : least w 4 6 3 = w 6 := by
    rcases min_choice (w 4) (min (w 6) (w 3)) with e|e
    · change least w 4 6 3 = w 4 at e
      linarith only [e,h4,a,b]
    rcases min_choice (w 6) (w 3) with f|f
    · exact e.trans f
    have he : least w 4 6 3 = w 3 := e.trans f
    linarith only [he,h3,a,b]
  rw [h7,h1,h6,charge]
  exact le_of_eq (by ring)

theorem ClosedExpansion.far0_bound (h : ClosedExpansion x w) (hle : 5 * w 0 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far0_valid 0 25 274110 (55268) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.far2_bound (h : ClosedExpansion x w) (hle : 5 * w 2 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far2_valid 2 100 1273725 (8330) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.far3_bound (h : ClosedExpansion x w) (hle : 5 * w 3 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far3_valid 3 25 404995 (-101794) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.far4_bound (h : ClosedExpansion x w) (hle : 5 * w 4 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far4_valid 4 25 321835 (-2002) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.far5_bound (h : ClosedExpansion x w) (hle : 5 * w 5 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far5_valid 5 25 406810 (-103972) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.far8_bound (h : ClosedExpansion x w) (hle : 5 * w 8 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := h.linear far8_valid 8 4 56015 (-5746) (by decide +kernel) (by decide +kernel)
  push_cast at hq
  linarith only [hq,hle]

theorem ClosedExpansion.rich (h : ClosedExpansion x w) (ha : benchmark ≤ normSum x) : Rich w := by
  have hc := h.full_charge ha
  have hp : 0 ≤ charge w := add_nonneg (add_nonneg (h.pos 1) (h.pos 6)) (h.pos 7)
  constructor
  · exact le_of_not_gt fun e => (h.score hp hc (h.far0_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp hc (h.far2_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp hc (h.far3_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp hc (h.far4_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp hc (h.far5_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp hc (h.far8_bound e.le)).not_ge ha

end

end QubitSettings.Seven.Census.Thirteen.MarkedPair
