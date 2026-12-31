import QubitMeasurements.Seven.TenthFrameCone

/-! Eliminate both lengths in the joint test without division. The sign of the right side is necessary before squaring. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Expansion.balance (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 0‖ * gain (squares x) w ≤ ‖x 1‖ * cost (squares x) w := by
  obtain ⟨u,hu⟩ := directions_exist x
  have hk := h.toInput.closed ho hu (fun q hq => (h.crossing q hq).1)
    (v := motion x w) (fun q hq => (h.crossing q hq).2)
  have z := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (norm_nonneg (x 0)) (norm_nonneg (x 1))) hk
  have hf (i : Fin 7) :
      ‖x i‖ * inner ℝ (u i) (motion x w) = inner ℝ (x i) (motion x w) := by
    rw [← real_inner_smul_left,← hu.along i]
  rw [inner_add_left,mul_add,mul_comm ‖x 0‖ ‖x 1‖,mul_assoc,hf 0,
    mul_comm ‖x 1‖ ‖x 0‖,mul_assoc,hf 1] at z
  have e := h.entries
  rw [motion,inner_add_right,inner_add_right,inner_sub_right,inner_sub_right] at z
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,
    e.g01,e.g03,e.g06,e.g13,e.g16] at z
  unfold gain cost
  change ‖x 0‖ * (delta (squares x) w * ‖x 1‖ ^ 2 + _ + _) ≤ _
  linarith only [z]

theorem Expansion.screen (h : Expansion x w) (ho : normSum x = R 7) :
    Screen (squares x) w := by
  have hk := h.balance ho
  have hp := mul_pos h.nonzero.1 h.positive.2.2.2
  have hc : 0 < cost (squares x) w := pos_of_mul_pos_right (hp.trans_le hk) (norm_nonneg _)
  have ht := pow_le_pow_left₀ hp.le hk 2
  rw [mul_pow,mul_pow] at ht
  exact ⟨hc,ht⟩

theorem Expansion.root_screen (h : Expansion x w) {r : Fin 7 → ℝ} (hr : Root w r)
    (ho : normSum x = R 7) : Screen r w := by
  rw [h.root_iff.mp hr]
  exact h.screen ho

theorem Expansion.exclude_of_fail (h : Expansion x w) {r : Fin 7 → ℝ}
    (hr : Root w r) (hs : ¬ Screen r w) : normSum x < R 7 :=
  lt_of_le_of_ne ((isGreatest_R 7).2 ⟨_,h.cap,rfl⟩) fun he => hs (h.root_screen hr he)

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
