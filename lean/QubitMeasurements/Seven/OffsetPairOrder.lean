import QubitMeasurements.Seven.OffsetPairRank

/-! Two exchanges at optimality. Use the actual exceptional flips in each orientation. -/

namespace QubitSettings.Seven.Census.Thirteen.OffsetPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

theorem matched54 : ∀ q ∈ local980, Slack.word q 4 = -Slack.word q 5 →
    Transport.encode (SixContacts.flip (Slack.word q) 4) ∈ insert (single 0) local980 := by
  decide +kernel

theorem Expansion.cost54 (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 5‖ * ‖x 4‖ ≤ ‖x 4‖^2 + 2 * w 0 := by
  have hp : 0 < inner ℝ (x 4) (x 5) := by
    rw [h.entries.g45]
    exact add_pos (h.strict 4) (h.strict 7)
  obtain ⟨he,hf⟩ := CrossPair.pair_pos hp
  refine SplitPair.order_of_bounded h.toInput.cap h.toInput.pattern ho (h.strict 0) ?_
    ⟨35,by decide +kernel,by decide +kernel⟩ hf he
  intro q hq hsg
  rcases Finset.mem_insert.mp (matched54 q hq hsg) with e | t
  · rw [e,h.single_deficit]
  exact ((h.toInput.pattern _).mpr t).trans_le (mul_nonneg (by norm_num) (h.pos 0))

def turned (x : Fin 7 → V3) := Transport.switch (Equiv.refl _) signs x
def active : Finset (Fin 64) := {0,6,14,30,32,33,34,49,50,54,59,62,63}

theorem orientation : Transport.mask (Equiv.refl _) signs active = local980 := by
  decide +kernel

theorem turned_norm (x : Fin 7 → V3) (i : Fin 7) : ‖turned x i‖ = ‖x i‖ := by
  simp only [turned,Transport.switch,norm_units_zsmul,Equiv.refl_apply]

theorem turned_exact (h : Input x) : Transport.Exact (turned x) active := by
  rw [turned,Transport.exact_switch_iff,orientation]
  exact h.pattern

theorem matched60 : ∀ q ∈ active, Slack.word q 0 = -Slack.word q 6 →
    Transport.encode (SixContacts.flip (Slack.word q) 0) ∈ insert 4 active := by
  decide +kernel

theorem Expansion.deficit4 (h : Expansion x w) :
    1 - ‖row (turned x) 4‖^2 = 8 * w 4 := by
  have he : Slack.deficit (turned x) 4 = Slack.deficit x (Transport.perm (Equiv.refl _) signs 4) :=
    Transport.deficit_eq (O := LinearIsometryEquiv.refl ℝ _) (fun _ => rfl) _
  rw [show Transport.perm (Equiv.refl _) signs 4 = single 4 by decide +kernel] at he
  exact he.trans (h.single_deficit 4)

theorem Expansion.cost60 (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 6‖ * ‖x 0‖ ≤ ‖x 0‖^2 + 2 * w 4 := by
  have he := turned_exact h.toInput
  have hr := Transport.switch_related (Equiv.refl _) signs x
  have hc : maxSignedSum (turned x) ≤ 1 := hr.cap.trans_le h.toInput.cap
  have hs : normSum (turned x) = R 7 := hr.length.trans ho
  have hp : 0 < inner ℝ (x 0) (-x 6) := by
    rw [inner_neg_right,h.entries.g06]
    linarith only [h.strict 8]
  obtain ⟨hd,hg⟩ := CrossPair.pair_pos hp
  rw [norm_neg] at hg
  rw [← turned_norm x 0] at hd ⊢
  rw [← turned_norm x 6] at hg ⊢
  refine SplitPair.order_of_bounded hc he hs (h.strict 4) ?_
    ⟨33,by decide +kernel,by decide +kernel⟩ hg hd
  intro q hq hsg
  rcases Finset.mem_insert.mp (matched60 q hq hsg) with e | t
  · rw [e,h.deficit4]
  exact ((he _).mpr t).trans_le (mul_nonneg (by norm_num) (h.pos 4))

theorem Expansion.split54 (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 5‖^2 ≤ ‖x 4‖^2 + 6 * w 0 ∨ ‖x 4‖^2 ≤ 2 * w 0 := by
  have hp : 0 < inner ℝ (x 4) (x 5) := by
    rw [h.entries.g45]
    exact add_pos (h.strict 4) (h.strict 7)
  exact TiltedPair.branches (norm_nonneg _) (CrossPair.pair_pos hp).1 (h.strict 0) (h.cost54 ho)

theorem Expansion.split60 (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 6‖^2 ≤ ‖x 0‖^2 + 6 * w 4 ∨ ‖x 0‖^2 ≤ 2 * w 4 := by
  have hp : 0 < inner ℝ (x 0) (-x 6) := by
    rw [inner_neg_right,h.entries.g06,neg_neg]
    exact h.strict 8
  exact TiltedPair.branches (norm_nonneg _) (CrossPair.pair_pos hp).1 (h.strict 4) (h.cost60 ho)

end

end QubitSettings.Seven.Census.Thirteen.OffsetPair
