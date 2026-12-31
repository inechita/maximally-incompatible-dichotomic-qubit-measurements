import QubitMeasurements.Seven.MarkedClosedCuts

/-!
# A comparison with no optimality or exact-support premise

The three additional rows 3, 23 and 50 distinguish the boundary where the
cube argument applies. Any one missing row gives a strictly positive charge.
-/

namespace QubitSettings.Seven.Census.Thirteen.MarkedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

open CubeWinner (TightOn)

theorem ClosedExpansion.parts (h : ClosedExpansion x w) :
    axSq x + bodySq x + 2 * (base w + charge w) = 1 := by
  have ht := h.total_trace
  rw [SplitPair.sum7,mass,sum9] at ht
  unfold axSq bodySq base charge
  linarith only [ht]

theorem ClosedExpansion.bodies (h : ClosedExpansion x w) : 2 * base w ≤ bodySq x := by
  have he := sq_nonneg ‖x 0 + x 2 - x 4 + x 6‖
  have e := h.entries
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,e.g02,e.g04,
    e.g06,e.g24,e.g26,e.g46] at he
  unfold bodySq base
  linarith only [he]

theorem ClosedExpansion.weighted (h : ClosedExpansion x w) {u : Fin 7 → V3} (hu : Directions x u) :
    (2 * ax x + √3 * body x)^2 / 3 + penalty w (scaled u) ≤
      4 * axSq x + 3 * bodySq x + 10 * base w + 11 * charge w := by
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
  rw [frame_square ht,correction_square,corrected_sum] at hf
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
  linarith only [hf,he,hm]

theorem ClosedExpansion.allocate (h : ClosedExpansion x w) (hr : Rich w)
    {u : Fin 7 → V3} (hu : Directions x u) :
    441 * charge w ≤ 250 * penalty w (scaled u) := by
  have h1 := mul_le_mul_of_nonneg_left (Payment.bound pay1_valid hu) (h.pos 1)
  have h6 := mul_le_mul_of_nonneg_left (Payment.bound pay6_valid hu) (h.pos 6)
  have h7 := mul_le_mul_of_nonneg_left (Payment.bound pay7_valid hu) (h.pos 7)
  unfold mainCost cost at h1 h6 h7
  have hq (i : Fin 9) (e : 6 * charge w ≤ 5 * w i) :=
    mul_le_mul_of_nonneg_right e (sq_nonneg ‖combination (scaled u) i‖)
  have hp : 441 * charge w ≤ 250 * penalty w (scaled u) := by
    rw [penalty,sum9]
    have e0 := hq 0 hr.g0
    have e2 := hq 2 hr.g2
    have e3 := hq 3 hr.g3
    have e4 := hq 4 hr.g4
    have e5 := hq 5 hr.g5
    have e8 := hq 8 hr.g8
    unfold charge at e0 e2 e3 e4 e5 e8 ⊢
    linarith only [h1,h6,h7,e0,e2,e3,e4,e5,e8]
  exact hp

theorem ClosedExpansion.strict_score (h : ClosedExpansion x w) (hd : 0 < charge w) :
    normSum x < benchmark := by
  by_contra! ha
  obtain ⟨u,hu⟩ := directions_exist x
  have hs := scalar_strict h.parts h.bodies hd (h.weighted hu) (h.allocate (h.rich ha) hu)
  have hp : 0 < benchmark := by unfold benchmark; positivity
  have hle := pow_le_pow_left₀ hp.le ha 2
  have hlt := mul_lt_mul_of_pos_left hs (pow_pos hp 2)
  linarith only [length_bound x,hle,hlt]

theorem ClosedExpansion.zero_charge (h : ClosedExpansion x w) (hz : charge w ≤ 0) :
    Slack.deficit x 3 = 0 ∧ Slack.deficit x 23 = 0 ∧ Slack.deficit x 50 = 0 := by
  unfold charge at hz
  have he (j : Fin 9) : Slack.deficit x (single j) = 8 * w j := h.single_deficit j
  change Slack.deficit x (single 7) = 0 ∧ Slack.deficit x (single 1) = 0 ∧
    Slack.deficit x (single 6) = 0
  rw [he,he,he]
  constructor
  · linarith only [hz,h.pos 1,h.pos 6,h.pos 7]
  constructor <;> linarith only [hz,h.pos 1,h.pos 6,h.pos 7]

theorem strict_of_missing (hc : maxSignedSum x ≤ 1) (ht : TightOn x local0812)
    (hm : Slack.deficit x 3 ≠ 0 ∨ Slack.deficit x 23 ≠ 0 ∨ Slack.deficit x 50 ≠ 0) :
    normSum x < benchmark := by
  obtain ⟨w,h⟩ := expand_closed hc ht
  apply h.strict_score
  by_contra! hz
  obtain ⟨h3,h23,h50⟩ := h.zero_charge hz
  exact hm.elim (fun e => e h3) (fun h' => h'.elim (fun e => e h23) (fun e => e h50))

theorem closed_alternative (hc : maxSignedSum x ≤ 1) (ht : TightOn x local0812) :
    normSum x < benchmark ∨ CubeWinner.Input x := by
  by_cases hm : Slack.deficit x 3 ≠ 0 ∨ Slack.deficit x 23 ≠ 0 ∨ Slack.deficit x 50 ≠ 0
  · exact .inl (strict_of_missing hc ht hm)
  push Not at hm
  right
  refine ⟨hc,fun t h => ?_⟩
  have hface : CubeWinner.face = insert 3 (insert 23 (insert 50 local0812)) := by
    decide +kernel
  rw [hface, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at h
  rcases h with rfl | rfl | rfl | h
  · exact hm.1
  · exact hm.2.1
  · exact hm.2.2
  · exact ht _ h

theorem closed_score (hc : maxSignedSum x ≤ 1) (ht : TightOn x local0812) :
    normSum x ≤ benchmark ∧ (normSum x = benchmark ↔ Rotated x witness) := by
  rcases closed_alternative hc ht with h|h
  · exact ⟨h.le,fun e => (h.ne e).elim,CubeWinner.orbit_length⟩
  exact ⟨h.upper,h.iff_rotated⟩

theorem strict_of_subset {S : Finset (Fin 64)} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x S) (ht : local0812 ⊆ S) (hs : S.card ≤ 15) :
    normSum x < benchmark := by
  rcases closed_alternative hc (fun t h => (he t).mpr (ht h)) with h|h
  · exact h
  have hsub : CubeWinner.face ⊆ S := fun t h' => (he t).mp (h.tight t h')
  have hh := (Finset.card_le_card hsub).trans hs
  rw [CubeWinner.sixteen.1] at hh
  omega

end

end QubitSettings.Seven.Census.Thirteen.MarkedPair
