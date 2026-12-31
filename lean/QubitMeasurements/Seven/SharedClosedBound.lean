import QubitMeasurements.Seven.SharedClosedCuts

/-!
# Strict benchmark comparison at (14,44)

In the local A5 coordinates word 23 is now tight. The missing word 50
ensures that the total charged mass is still strictly positive.
-/

namespace QubitSettings.Seven.Census.Thirteen.SharedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq base scaled_sum)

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

open MarkedPair (scalar_strict length_bound)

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

theorem closed_opposite (hc : maxSignedSum x ≤ 1)
    (ht : ∀ t ∈ local0289, Slack.deficit x t = 0) (hm : Slack.deficit x 50 ≠ 0) :
    normSum x < benchmark := by
  obtain ⟨v,h⟩ := expand_closed hc ht
  apply h.strict_score
  by_contra! hz
  apply hm
  have he : Slack.deficit x (single 6) = 8 * v 6 := h.single_deficit 6
  change Slack.deficit x 50 = 8 * v 6 at he
  unfold charge at hz
  linarith only [hz,he,h.pos 1,h.pos 6,h.pos 7]

def oppositePlace : Place :=
  ⟨⟨![3,6,4,1,5,0,2], ![5,3,6,0,2,4,1],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,-1,1,1,1,1,1]⟩

set_option maxHeartbeats 8000000 in
theorem opposite_mask :
    Transport.mask oppositePlace.σ oppositePlace.d (insert 23 local0289) =
      unpack 940648829187 := by decide +kernel

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark14opposite (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 940648829187))) :
    normSum x < benchmark := by
  let y := Transport.switch oppositePlace.σ oppositePlace.d (Transport.switch σ d x)
  have h₁ := Transport.switch_related oppositePlace.σ oppositePlace.d (Transport.switch σ d x)
  have h₂ := Transport.switch_related σ d x
  have hy : Transport.Exact y (insert 23 local0289) := by
    unfold y
    rwa [Transport.exact_switch_iff, opposite_mask, Transport.exact_switch_iff]
  have cap : maxSignedSum y ≤ 1 := (h₁.cap.trans h₂.cap).trans_le hc
  refine (h₁.length.trans h₂.length).symm.trans_lt (closed_opposite cap ?_ ?_)
  · exact fun t h => (hy t).mpr (Finset.mem_insert_of_mem h)
  · exact fun h => (by decide +kernel : (50 : Fin 64) ∉ insert 23 local0289) ((hy 50).mp h)

theorem benchmark14opposite_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 940648829187))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark14opposite σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.SharedPair
