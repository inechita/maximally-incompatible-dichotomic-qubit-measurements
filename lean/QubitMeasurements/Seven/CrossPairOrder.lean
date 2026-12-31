import QubitMeasurements.Seven.CrossPairFaces

/-! A strict two-column ascent direction for the reversed order. The argument allows ties on every first-column flip. -/

namespace QubitSettings.Seven.Census.Thirteen.CrossPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


variable {L : Finset (Fin 64)} {i j : Fin 7}

/-- A moving row rules out equal unit directions. A strict reversal then
produces an inward direction with a strictly positive first variation. -/
theorem order_of_matched (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x L)
    (ho : normSum x = R 7) (hm : matched L i j)
    (hw : ∃ q ∈ L, Slack.word q j = -Slack.word q i)
    (hi : 0 < ‖x i‖) (hj : 0 < ‖x j‖) : ‖x i‖ ≤ ‖x j‖ := by
  obtain ⟨u,hu⟩ := directions_exist x
  have hn : u i ≠ u j := by
    obtain ⟨q,hq,hs⟩ := hw
    obtain ⟨ht,hf⟩ := pair_costs hu hc he hm hi hj hq hs
    intro heq
    rw [heq,hf] at ht
    linarith only [hi,hj,ht]
  have hd : 0 < 1 - inner ℝ (u i) (u j) := by
    have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2
    rw [norm_sub_sq_real,hu.unit,hu.unit] at hp
    linarith only [hp]
  by_contra! hlt
  let r := (‖x i‖ + ‖x j‖)/2
  have hr : ‖x j‖ < r := by unfold r; linarith only [hlt]
  have hs : r < ‖x i‖ := by unfold r; linarith only [hlt]
  let v := -(‖x j‖ • u i + r • u j)
  have hv : ∀ q ∈ L, Slack.word q j = -Slack.word q i →
      inner ℝ (row x q) (Slack.word q i • v) < 0 := by
    intro q hq hsg
    obtain ⟨hp,hf⟩ := pair_costs hu hc he hm hi hj hq hsg
    unfold v
    rw [smul_neg,smul_add,comm_unit,comm_unit,inner_neg_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,hf]
    linarith only [mul_lt_mul_of_pos_left (hs.trans_le hp) hj]
  have hh := exchange_test hu hc he ho hm hv
  unfold v at hh
  rw [inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    hu.unit,hu.unit,real_inner_comm (u i) (u j)] at hh
  linarith only [hh,mul_pos (sub_pos.mpr hr) hd]

theorem flips25 : matched local157 2 5 := by
  unfold matched
  decide +kernel

theorem flips43 : matched local157 4 3 := by
  unfold matched
  decide +kernel

theorem Expansion.orders {w : Fin 12 → ℝ} (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 2‖ ≤ ‖x 5‖ ∧ ‖x 4‖ ≤ ‖x 3‖ := by
  obtain ⟨⟨hc,hf⟩,he,hd⟩ := h.lengths
  have ht := h.toInput
  exact ⟨order_of_matched ht.cap ht.pattern ho flips25
    ⟨56,by decide +kernel,by decide +kernel⟩ hc hf,
    order_of_matched ht.cap ht.pattern ho flips43
    ⟨56,by decide +kernel,by decide +kernel⟩ he hd⟩

end

end QubitSettings.Seven.Census.Thirteen.CrossPair
