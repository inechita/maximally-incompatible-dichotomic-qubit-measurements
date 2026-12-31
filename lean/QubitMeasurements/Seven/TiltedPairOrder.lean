import QubitMeasurements.Seven.TiltedPairGram

/-! Each ray is isolated by a missing row. Reorient G for the second comparison and keep the entire deficit at the one exceptional flip. -/

namespace QubitSettings.Seven.Census.Thirteen.TiltedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def single : Fin 9 → Fin 64 := ![39,23,15,59,60,49,50,32,30]

theorem isolated : ∀ j, single j ∉ local782 ∧
    ∀ i, rays i (Slack.word (single j)) = if i = j then 1 else 0 := by
  decide +kernel

theorem Expansion.single_deficit (h : Expansion x w) (j : Fin 9) :
    1 - ‖row x (single j)‖^2 = 8 * w j := by
  have hs := h.slack (Slack.word (single j))
  simpa [row,(isolated j).2,mul_ite] using hs

theorem Expansion.strict (h : Expansion x w) (j : Fin 9) : 0 < w j := by
  linarith only [h.single_deficit j,h.toInput.miss (isolated j).1]

theorem Expansion.tilt (h : Expansion x w) : inner ℝ (SplitPair.z x) (x 6) = -w 7 := by
  rw [SplitPair.z,inner_sub_left,h.entries.g06,h.entries.g16]
  ring

theorem Expansion.not_orthogonal (h : Expansion x w) :
    inner ℝ (SplitPair.z x) (x 6) < 0 := by
  rw [h.tilt]
  exact neg_neg_of_pos (h.strict 7)

theorem matched21 : CrossPair.matched local782 2 1 := by
  unfold CrossPair.matched
  decide +kernel

theorem Expansion.order21 (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 2‖ ≤ ‖x 1‖ := by
  have hc : 0 < inner ℝ (x 1) (x 2) := by
    rw [h.entries.g12]
    exact add_pos (h.strict 0) (h.strict 1)
  obtain ⟨a,b⟩ := CrossPair.pair_pos hc
  exact CrossPair.order_of_matched h.toInput.cap h.toInput.pattern ho matched21
    ⟨31,by decide +kernel,by decide +kernel⟩ b a

def signs : Fin 7 → ℤˣ := ![1,1,1,1,1,1,-1]

def turned (x : Fin 7 → V3) := Transport.switch (Equiv.refl _) signs x
def active : Finset (Fin 64) := {0,2,6,30,32,34,49,50,54,57,59,62,63}

theorem orientation : Transport.mask (Equiv.refl _) signs active = local782 := by
  decide +kernel

theorem turned_norm (x : Fin 7 → V3) (i : Fin 7) : ‖turned x i‖ = ‖x i‖ := by
  simp only [turned,Transport.switch,norm_units_zsmul,Equiv.refl_apply]

theorem turned_exact (h : Input x) : Transport.Exact (turned x) active := by
  rw [turned,Transport.exact_switch_iff,orientation]
  exact h.pattern

theorem matched63 : ∀ q ∈ active, Slack.word q 3 = -Slack.word q 6 →
    Transport.encode (SixContacts.flip (Slack.word q) 3) ∈ insert 22 active := by
  decide +kernel

theorem Expansion.deficit22 (h : Expansion x w) :
    1 - ‖row (turned x) 22‖^2 = 8 * w 1 := by
  have he : Slack.deficit (turned x) 22 = Slack.deficit x (Transport.perm (Equiv.refl _) signs 22) :=
    Transport.deficit_eq (O := LinearIsometryEquiv.refl ℝ _) (fun _ => rfl) _
  rw [show Transport.perm (Equiv.refl _) signs 22 = single 1 by decide +kernel] at he
  exact he.trans (h.single_deficit 1)

theorem Expansion.cost63 (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 6‖ * ‖x 3‖ ≤ ‖x 3‖^2 + 2 * w 1 := by
  have he := turned_exact h.toInput
  have hr := Transport.switch_related (Equiv.refl _) signs x
  have hc : maxSignedSum (turned x) ≤ 1 := hr.cap.trans_le h.toInput.cap
  have hs : normSum (turned x) = R 7 := hr.length.trans ho
  have hp : 0 < inner ℝ (x 3) (-x 6) := by
    rw [inner_neg_right,h.entries.g36]
    linarith only [h.strict 3,h.strict 6]
  obtain ⟨hd,hg⟩ := CrossPair.pair_pos hp
  rw [norm_neg] at hg
  rw [← turned_norm x 3] at hd ⊢
  rw [← turned_norm x 6] at hg ⊢
  refine SplitPair.order_of_bounded hc he hs (h.strict 1) ?_
    ⟨30,by decide +kernel,by decide +kernel⟩ hg hd
  intro q hq hsg
  rcases Finset.mem_insert.mp (matched63 q hq hsg) with e | t
  · rw [e,h.deficit22]
  exact ((he _).mpr t).trans_le (mul_nonneg (by norm_num) (h.pos 1))

end

end QubitSettings.Seven.Census.Thirteen.TiltedPair
