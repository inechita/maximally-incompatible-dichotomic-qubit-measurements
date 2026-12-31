import QubitMeasurements.Seven.TriplePairTest

/-!
# A closed ten-ray certificate for the octagon

Tightness of the thirteen indicated words suffices for the expansion in the
first fan. At (14,52), chamber word 48 is also tight. No division by its
slack or positivity assumption on the other coefficients is needed.
-/

namespace QubitSettings.Seven.Census.Thirteen.TriplePair

open SixContacts Interpolation
local notation "V" => EuclideanSpace ℝ (Fin 3)

def octagonPlace : Place :=
  ⟨⟨![1,0,2,4,3,5,6], ![1,0,2,4,3,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,1,-1]⟩

set_option maxHeartbeats 8000000 in
theorem octagon_mask :
    Transport.mask octagonPlace.σ octagonPlace.d (insert 48 (retained 1 608869)) =
      unpack 1391613445095 := by decide +kernel

variable {x : Fin 7 → V}

theorem closed538 (hc : maxSignedSum x ≤ 1)
    (ht : ∀ t ∈ retained 1 608869, Slack.deficit x t = 0) :
    normSum x < benchmark := by
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0538.family place538 hc ht
  let y := Transport.switch place538.σ place538.d x
  have ht0 : ‖∑ i, y i‖^2 = 1 := by
    have he := (eval_index place538 x 1).trans (ht _ (by decide +kernel))
    simpa only [y,Pi.one_apply,one_smul] using (sub_eq_zero.mp he).symm
  have h : Expansion y (push slot538 (fun a => c a / 8)) := by
    refine place_expansion _ _ _ fit538 ht0 (fun a => div_nonneg (hp a) (by norm_num)) ?_
    intro s
    unfold y
    rw [hs,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold rows538
    ring
  rw [← (Transport.switch_related place538.σ place538.d x).length]
  apply h.strict538
  have hn : ∀ j, slot538 j ≠ 10 := by decide +kernel
  exact Finset.sum_eq_zero fun j _ => if_neg (hn j)

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark14octagon (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1391613445095))) :
    normSum x < benchmark := by
  let y := Transport.switch octagonPlace.σ octagonPlace.d (Transport.switch σ d x)
  have h₁ := Transport.switch_related octagonPlace.σ octagonPlace.d (Transport.switch σ d x)
  have h₂ := Transport.switch_related σ d x
  have hy : Transport.Exact y (insert 48 (retained 1 608869)) := by
    unfold y
    rwa [Transport.exact_switch_iff, octagon_mask, Transport.exact_switch_iff]
  have cap : maxSignedSum y ≤ 1 := (h₁.cap.trans h₂.cap).trans_le hc
  exact (h₁.length.trans h₂.length).symm.trans_lt (closed538 cap fun t h =>
    (hy t).mpr (Finset.mem_insert_of_mem h))

theorem benchmark14octagon_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 1391613445095))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark14octagon σ d hc ht)

end QubitSettings.Seven.Census.Thirteen.TriplePair
