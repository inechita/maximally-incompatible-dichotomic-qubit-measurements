import QubitMeasurements.Seven.SplitGramSample

/-! A genuine tuple passes the old residual screen with the reversed length comparison. The frame bound discards it. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

open Interpolation

theorem Input.native_expansion (h : Input x) : ∃ w, Expansion x w := by
  have ht := h.pattern
  rw [native316] at ht
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0316.family place316 h.cap
    (fun t he => (ht t).mpr he)
  have heq : Transport.switch place316.σ place316.d x = x := by
    ext i
    simp [Transport.switch,place316]
  rw [heq] at hs
  refine ⟨fun a => c a / 8,h,fun a => div_nonneg (hp a) (by norm_num),?_⟩
  intro s
  rw [hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold rays
  ring

theorem Expansion.residual_of_pass (h : Expansion x w) (ht : Pass x) : Residual x w :=
  ⟨ht,h.product,h.dual_product,h.weighted_gap ht.first,h.weighted_left,h.loss_pos,h.deficit50⟩

namespace Sample

theorem sq (i : Fin 7) : ‖tuple i‖^2 = (value (coeff i) (coeff i) : ℝ) / den := by
  rw [← real_inner_self_eq_norm_sq]
  exact dot _ _

theorem entry (i j : Fin 7) :
    inner ℝ (tuple i) (tuple j) = (value (coeff i) (coeff j) : ℝ) / den := dot _ _

theorem v00 : value (coeff 0) (coeff 0) = 4431862919641950 := by decide +kernel
theorem v11 : value (coeff 1) (coeff 1) = 4559660259201450 := by decide +kernel
theorem v22 : value (coeff 2) (coeff 2) = 6620167113543750 := by decide +kernel
theorem v33 : value (coeff 3) (coeff 3) = 2764581786615870 := by decide +kernel
theorem v44 : value (coeff 4) (coeff 4) = 783827786243580 := by decide +kernel
theorem v55 : value (coeff 5) (coeff 5) = 1518224991372700 := by decide +kernel
theorem v66 : value (coeff 6) (coeff 6) = 31935686155735050 := by decide +kernel
theorem v45 : value (coeff 4) (coeff 5) = 794420053625250 := by decide +kernel
theorem v24 : value (coeff 2) (coeff 4) = 1112188075075350 := by decide +kernel
theorem v35 : value (coeff 3) (coeff 5) = 1112188075075350 := by decide +kernel
theorem v23 : value (coeff 2) (coeff 3) = 2859912193050900 := by decide +kernel

theorem pass : Pass tuple := by
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    norm_num [sq,v00,v11,den]
  · norm_num [entry,v45,v24,den]
  · norm_num [entry,v35,v23,den]
  · rw [entry,sq]
    apply le_of_sq_le_sq
    · rw [mul_pow,sq,sq]
      norm_num [v22,v55,v35,den]
    · norm_num [v55,v35,den]
  · rw [entry,sq]
    apply le_of_sq_le_sq
    · rw [mul_pow,sq,sq]
      norm_num [v44,v33,v35,den]
    · norm_num [v33,v35,den]

theorem reverse : ‖tuple 5‖ < ‖tuple 2‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [sq,sq]
  norm_num [v55,v22,den]

theorem outside : ¬ Spread tuple := by
  intro h
  have he := pow_le_pow_left₀ (norm_nonneg _) (h 6).2.le 2
  rw [sq] at he
  norm_num [v66,den] at he

theorem model :
    (∃ w, Expansion tuple w ∧ Residual tuple w) ∧ ‖tuple 5‖ < ‖tuple 2‖ ∧
    normSum tuple < benchmark ∧ normSum tuple < R 7 := by
  obtain ⟨w,h⟩ := input.native_expansion
  exact ⟨⟨w,h,h.residual_of_pass pass⟩,reverse,h.strict_of_spread outside⟩

end Sample

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
