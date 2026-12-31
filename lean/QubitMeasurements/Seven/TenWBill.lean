import QubitMeasurements.Seven.TenWPrice

/-! Incorporate the loss from the tilt and unequal radii into the
polynomial test. The competitive threshold includes equality. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail

open Thirteen.A4 (benchmark_lower)
set_option maxHeartbeats 3000000
noncomputable section

def debt (ρ a b M N loss : ℝ) :=
  ρ*(ρ+a)*(N*ρ^2-M*(153/500*ρ^2 + 29/99*(a-b)^2))-M*loss

variable {a b ρ f g H F T M N loss : ℝ}

theorem head_charge (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < ρ)
    (he : ρ^2 = a^2+b^2) (hf : f^2 = 2*ρ*(ρ-b)) (hg : g^2 < 2*ρ*(ρ-a))
    (hl : ρ*(ρ+a)*g^2+loss < 2*ρ^2*b^2) :
    ρ*(ρ+a)*((f+g)^2 + 29/99*(a-b)^2) + loss < ρ*(ρ+a)*(293/125*ρ^2) := by
  have hp : 0 ≤ a+b-ρ := sub_nonneg.mpr (le_of_sq_le_sq
    (by linarith only [he,mul_nonneg ha hb]) (add_nonneg ha hb))
  have hd : 2*(ρ-b)*(ρ-a) = (a+b-ρ)^2 := by linarith only [he]
  have hfg : f*g ≤ 99/70*ρ*(a+b-ρ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow f g]
    have hx := mul_le_mul_of_nonneg_left hg.le (sq_nonneg f)
    rw [hf] at hx ⊢
    linarith only [hx,congrArg (fun t : ℝ => 2*ρ^2*t) hd,sq_nonneg (ρ*(a+b-ρ))]
  have he' : f^2+2*f*g+2*ρ*(ρ-a)+29/99*(a-b)^2 ≤ 293/125*ρ^2 := by
    linarith only [he,hf,hfg,sq_nonneg (99/70*ρ-a-b),sq_nonneg ρ]
  have h₁ := mul_le_mul_of_nonneg_left he' (mul_nonneg hr.le (add_nonneg hr.le ha))
  linarith only [h₁,hl,congrArg (fun t : ℝ => 2*ρ^2*t) he]

theorem debt_pos (ha : 0 ≤ a) (hr : 0 < ρ) (hh : 0 < H) (hm : 0 < M)
    (he : ρ^2 + H^2 = 1)
    (hf : ρ*(ρ+a)*(F^2 + 29/99*(a-b)^2)+loss < ρ*(ρ+a)*(293/125*ρ^2))
    (ht : M*T^2 ≤ H^2*(M+N))
    (hl : benchmark ≤ F+T) :
    0 < debt ρ a b M N loss := by
  have h₁ : 365/100 < (F+T)^2 := by
    linarith only [pow_lt_pow_left₀ (benchmark_lower.trans_le hl)
      (by norm_num) (by decide : (2 : ℕ) ≠ 0)]
  have h₂ : 365/100*ρ^2*H^2 < H^2*F^2+ρ^2*T^2 := by
    have h₃ := mul_lt_mul_of_pos_right h₁ (mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hh))
    linarith only [h₃,sq_nonneg (H^2*F-ρ^2*T),
      congrArg (fun x : ℝ => x*(H^2*F^2+ρ^2*T^2)) he]
  have hp := mul_pos hr (add_pos_of_pos_of_nonneg hr ha)
  have hv := mul_lt_mul_of_pos_left h₂ (mul_pos hm hp)
  have hu := mul_lt_mul_of_pos_left hf (mul_pos hm (sq_pos_of_pos hh))
  have hw := mul_le_mul_of_nonneg_left ht (mul_nonneg hp.le (sq_nonneg ρ))
  unfold debt
  apply lt_of_mul_lt_mul_left _ (sq_nonneg H)
  linarith only [hv,hu,hw]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
