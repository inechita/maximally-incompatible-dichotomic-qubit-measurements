import QubitMeasurements.Seven.NineScoreCuts

/-! Auxiliary body directions need no allocation. The six main directions
pay for the charged triangle even when other rays vanish. -/

namespace QubitSettings.Seven.Census.Thirteen.NineScore

open SixContacts A4
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum
  length_bound)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Fin 17 → ℝ}

set_option maxHeartbeats 2000000

theorem Expansion.parts (h : Expansion x w) :
    axSq x + bodySq x + 2 * (total w - w 1 + w 1) = 1 := by
  have ht := h.trace
  rw [SplitPair.sum7] at ht
  unfold axSq bodySq
  linarith only [ht]

theorem Expansion.bodies (h : Expansion x w) : 2 * (total w - w 1) ≤ bodySq x := by
  have he := sq_nonneg ‖x 0 + x 2 - x 4 + x 6‖
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,
    h.offdiag (i := 0) (j := 2) (by decide), h.offdiag (i := 0) (j := 4) (by decide),
    h.offdiag (i := 0) (j := 6) (by decide), h.offdiag (i := 2) (j := 4) (by decide),
    h.offdiag (i := 2) (j := 6) (by decide), h.offdiag (i := 4) (j := 6) (by decide)] at he
  have hb : ∀ a, multiplicity a - (if a = 1 then 1 else 0) ≤ mixedTable a 0 2 - mixedTable a 0 4 + mixedTable a 0 6 -
      mixedTable a 2 4 + mixedTable a 2 6 - mixedTable a 4 6 := by decide +kernel
  have hm (a : Fin 17) : (multiplicity a : ℝ) -
      (if a = 1 then 1 else 0) ≤ (mixedTable a 0 2 : ℝ) - (mixedTable a 0 4 : ℝ) +
      (mixedTable a 0 6 : ℝ) - (mixedTable a 2 4 : ℝ) + (mixedTable a 2 6 : ℝ) -
      (mixedTable a 4 6 : ℝ) := by exact_mod_cast hb a
  have hv := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => mul_le_mul_of_nonneg_left (hm a) (h.pos a))
  simp only [mul_sub,mul_add,mul_ite,mul_zero,mul_one,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hv
  unfold bodySq total
  linarith only [he,hv]



theorem Expansion.discount (h : Expansion x w) :
    ∑ i, correction w i i * (size i : ℝ) < 10 * (total w - w 1) + 11 * w 1 := by
  have hd : ∀ a, ∑ i, mixedTable a i i * size i ≤
      10 * multiplicity a + if a = 1 then 1 else 0 := by decide +kernel
  have he (a : Fin 17) : ((∑ i, mixedTable a i i * size i : ℤ) : ℝ) ≤
      10 * (multiplicity a : ℝ) + if a = 1 then 1 else 0 := by exact_mod_cast hd a
  have hs : ∀ a : Fin 17, 11 ≤ a.val → ∑ i, mixedTable a i i * size i <
      10 * multiplicity a + if a = 1 then 1 else 0 := by decide +kernel
  obtain ⟨j,hj,hpos⟩ := h.extra
  have hs' : ((∑ i, mixedTable j i i * size i : ℤ) : ℝ) <
      10 * (multiplicity j : ℝ) + if j = 1 then 1 else 0 := by exact_mod_cast hs j hj
  have hv := Finset.sum_lt_sum (s := Finset.univ)
    (fun a _ => mul_le_mul_of_nonneg_left (he a) (h.pos a))
    ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left hs' hpos⟩
  simp only [mul_add,mul_ite,mul_zero,mul_one,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at hv
  unfold correction
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum,← Int.cast_mul,← Int.cast_sum]
  refine hv.trans_le ?_
  have ht : (∑ a, w a * (10 * (multiplicity a : ℝ))) = 10 * total w := by
    rw [total,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [ht]
  linarith only []

theorem Expansion.weighted (h : Expansion x w) {u : Fin 7 → V3} (hu : Directions x u) :
    (2 * ax x + √3 * body x)^2 / 3 + penalty w (scaled u) <
      4 * axSq x + 3 * bodySq x + 10 * (total w - w 1) + 11 * w 1 := by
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
  rw [frame_square ht,correction_square] at hf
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
  linarith only [hf,he,hm,h.discount]

theorem shared_row (u : Idx → V3) (i : Fin 9) (j : Fin 17)
    (he : MarkedPair.factors i = factors j) :
    MarkedPair.combination u i = combination u j := by
  simp only [MarkedPair.combination,combination,he]

theorem allocate_terms (w t : Fin 17 → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i)
    (hr : Rich w)
    (hp : 441 ≤ 300 * (t 0 + t 2 + t 3 + t 4 + t 5 + t 8) + 250 * t 1) :
    441 * w 1 ≤ 250 * ∑ i, w i * t i := by
  have hq (i : Fin 17) (e : 6 * w 1 ≤ 5 * w i) :=
    mul_le_mul_of_nonneg_right e (ht i)
  have hn i := mul_nonneg (hw i) (ht i)
  rw [sum17]
  linarith only [mul_le_mul_of_nonneg_left hp (hw 1),hq 0 hr.g0,hq 2 hr.g2,
    hq 3 hr.g3,hq 4 hr.g4,hq 5 hr.g5,hq 8 hr.g8,hn 6,hn 7,hn 9,hn 10,
    hn 11,hn 12,hn 13,hn 14,hn 15,hn 16]

theorem Expansion.allocate (h : Expansion x w) (hr : Rich w)
    {u : Fin 7 → V3} (hu : Directions x u) :
    441 * w 1 ≤ 250 * penalty w (scaled u) := by
  have hp := MarkedPair.Payment.bound MarkedPair.pay1_valid hu
  unfold MarkedPair.mainCost MarkedPair.cost at hp
  rw [shared_row _ 0 0 (by rfl),
      shared_row _ 2 2 (by rfl),
      shared_row _ 3 3 (by rfl),
      shared_row _ 4 4 (by rfl),
      shared_row _ 5 5 (by rfl),
      shared_row _ 8 8 (by rfl),
      shared_row _ 1 1 (by rfl)] at hp
  exact allocate_terms w (fun i => ‖combination (scaled u) i‖^2) h.pos
    (fun _ => sq_nonneg _) hr hp

/-- The strict weighted estimate covers the boundary where the charge is zero. -/
theorem scalar_strict {A B C D M d P : ℝ}
    (ht : C + D + 2 * (M+d) = 1) (hh : 2 * M ≤ D) (hd : 0 ≤ d)
    (hf : (2 * A + √3 * B)^2 / 3 + P < 4 * C + 3 * D + 10 * M + 11 * d)
    (hp : 441 * d ≤ 250 * P) : MarkedPair.form A B C D < 1 := by
  have he : 0 < MarkedPair.eta := by linarith only [MarkedPair.eta_range.1]
  have h1 : 0 ≤ 5 * MarkedPair.eta / 3 - 1 := by linarith only [MarkedPair.eta_range.1]
  have h2 : 0 ≤ 2 - MarkedPair.eta / 3 * (11 - 441 / 250) := by
    linarith only [MarkedPair.eta_range.2]
  unfold MarkedPair.form MarkedPair.coeff
  linarith only [ht,mul_lt_mul_of_pos_left hf he,mul_le_mul_of_nonneg_left hp he.le,
    mul_le_mul_of_nonneg_left hh h1,mul_nonneg h2 hd]

theorem Expansion.strict (h : Expansion x w) : normSum x < benchmark := by
  by_contra! ha
  obtain ⟨u,hu⟩ := directions_exist x
  have hs := scalar_strict h.parts h.bodies (h.pos 1)
    (h.weighted hu) (h.allocate (h.rich ha) hu)
  have hp : 0 < benchmark := by unfold benchmark; positivity
  have hle := pow_le_pow_left₀ hp.le ha 2
  have hlt := mul_lt_mul_of_pos_left hs (pow_pos hp 2)
  linarith only [length_bound x,hle,hlt]

end

end QubitSettings.Seven.Census.Thirteen.NineScore
