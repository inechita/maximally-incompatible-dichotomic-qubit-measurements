import QubitMeasurements.Seven.DoubleLengths

/-! The doubled contact chart. All variables come from one tuple, with common loss parameters. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Chart (a c d n v m f g h : ℝ) : Prop where
  lens : Lengths f m g h
  axis : 0 < a
  base : 0 < c
  flip : 0 < d
  mid : 0 ≤ n
  other : 0 ≤ v
  sphere : a^2 + c^2 + d^2 = 1
  circle : c^2 + d^2 = n^2 + v^2
  pivot : hyp c d * m = c * v - d * n
  short : a ≤ f
  first : f^2 ≤ a^2 + gap c a ^ 2
  joint : ∃ t s : ℝ, 0 ≤ t ∧ t ≤ gap a n ∧ 0 ≤ s ∧ s ≤ 1 ∧
    g^2 ≤ n^2 + gap a n * t ∧
    h^2 ≤ d^2 + gap a d ^ 2*s + gap c d ^ 2*(1-s) ∧
    (a + t + gap a d * s)^2 + m^2 ≤ 1

variable {y c X Y Z U W : V3}

theorem join_pair (hs : Scene y c (U+W) X (Y+Z) (X-(U+W)) (Z-Y) (W-U))
    (ha : 0 < ‖y‖) (hc : 0 < ‖c‖) (hd : 0 < ‖U+W‖) :
    ∃ t s : ℝ, 0 ≤ t ∧ t ≤ gap ‖y‖ ‖Y+Z‖ ∧ 0 ≤ s ∧ s ≤ 1 ∧
      (‖Y‖+‖Z‖)^2 ≤ ‖Y+Z‖^2 + gap ‖y‖ ‖Y+Z‖ * t ∧
      (‖U‖+‖W‖)^2 ≤ ‖U+W‖^2 + gap ‖y‖ ‖U+W‖ ^ 2*s + gap ‖c‖ ‖U+W‖ ^ 2*(1-s) ∧
      (‖y‖ + t + gap ‖y‖ ‖U+W‖ * s)^2 + ‖X‖^2 ≤ 1 := by
  let p := |inner ℝ y (W-U)| / ‖y‖
  let q := |inner ℝ c (W-U)| / ‖c‖
  let t := inner ℝ y (Z-Y) / ‖y‖
  have hp : ‖y‖ * p = |inner ℝ y (W-U)| := mul_div_cancel₀ _ ha.ne'
  have hq : ‖c‖ * q = |inner ℝ c (W-U)| := mul_div_cancel₀ _ hc.ne'
  have ht : ‖y‖ * t = inner ℝ y (Z-Y) := mul_div_cancel₀ _ ha.ne'
  have hp0 : 0 ≤ p := by unfold p; positivity
  have hq0 : 0 ≤ q := by unfold q; positivity
  have ht0 : 0 ≤ t := div_nonneg hs.extra.2.2 ha.le
  have hproj := hs.first.projections _ ha hc hp hq
  have proj : p^2 + q^2 ≤ ‖W-U‖^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [hproj,sq_nonneg (inner ℝ (U+W) (W-U))]
  have he := hs.cost
  rw [← hp,← hq] at he
  obtain ⟨s,hs0,hs1,ep,hh⟩ := last_cost ha.le hc.le hd hp0 hq0 (norm_add_le U W)
    he proj ((pair_product U W).trans hproj)
  refine ⟨t,s,ht0,gap_le ha.le ?_,hs0,hs1,
    middle_cost ht0 (hs.middle ha hd ht (pair_product Y Z)),hh,?_⟩
  · have hc' := real_inner_le_norm y (Z-Y)
    have hl : t ≤ ‖Z-Y‖ := le_of_mul_le_mul_left (ht.trans_le hc') ha
    linarith only [hs.extra.2.1,ht,pow_le_pow_left₀ ht0 hl 2]
  · rw [← ep]
    exact hs.share ha hp ht hp0 ht0

end

end QubitSettings.Seven.Census.Thirteen.Doubled
