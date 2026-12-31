import QubitMeasurements.Seven.OmitCutResults

/-! Unit axes and their exact signed correlations. All three lengths are positive on the closed small-deficit domain. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {A B C U V W H : V3} {d e f : ℝ}

def rho (B C : V3) := -inner ℝ (axis B) (axis C)

theorem normalized (h : 1 ≤ 11*‖A‖) : ‖A‖ • axis A = A := by
  rw [axis,smul_smul,mul_inv_cancel₀ (show ‖A‖ ≠ 0 by linarith),one_smul]

theorem Block.identity (h : Block A B C U V W d e f 47) : d = ‖B‖*‖C‖*rho B C := by
  have hh : inner ℝ (‖B‖ • axis B) (‖C‖ • axis C) = -d := by
    rw [normalized h.y,normalized h.z,h.first.angle]
  rw [real_inner_smul_left,real_inner_smul_right] at hh
  unfold rho
  linarith only [hh]

theorem Block.rates (h : Block A B C U V W d e f 47) :
    0 ≤ rho B C ∧ rho B C ≤ 47*d := by
  refine ⟨?_,(neg_le_abs _).trans (axis_bound h.y h.z h.first.paid.le h.yz h.first.angle)⟩
  have hp := h.first.paid
  rw [h.identity] at hp
  exact (pos_of_mul_pos_right hp (mul_nonneg (norm_nonneg _) (norm_nonneg _))).le

theorem Block.range (h : Block A B C U V W d e f 47) :
    rho B C + rho C A + rho A B ≤ 141/1000 := by
  linarith only [h.rates.2,h.turn.rates.2,h.turn.turn.rates.2,h.small]

theorem Block.off (h : Block A B C U V W d e f 47) :
    inner ℝ (axis B) U = ‖C‖*rho B C ∧ inner ℝ (axis C) U = ‖B‖*rho B C := by
  have he := h.identity
  constructor
  · have hh : inner ℝ (‖B‖ • axis B) U = d := by rw [normalized h.y,real_inner_comm,h.first.next]
    rw [real_inner_smul_left] at hh
    apply mul_left_cancel₀ (show ‖B‖ ≠ 0 by linarith only [h.y])
    linarith only [hh,he]
  · have hh : inner ℝ (‖C‖ • axis C) U = d := by rw [normalized h.z,real_inner_comm,h.first.last]
    rw [real_inner_smul_left] at hh
    apply mul_left_cancel₀ (show ‖C‖ ≠ 0 by linarith only [h.z])
    linarith only [hh,he]

theorem Block.height (h : Block A B C U V W d e f 47) :
    8375/10000+‖A‖^2 ≤ along A U ^ 2 ∧ 915/1000 ≤ along A U ∧ along A U ≤ 98/100 := by
  have ht := (axial (P:=U) (show 0 < ‖A‖ by linarith only [h.x])).2.2
  have hd := h.first.paid.le
  have he := h.second.paid.le
  have hf := h.third.paid.le
  have hj : ‖err A U‖^2 + 2*d ≤ 24/1000 := by
    have hu := mul_le_mul_of_nonneg_left h.small
      (show 0 ≤ 242*d+47^2*(e+f) by positivity)
    linarith only [h.error,mul_le_mul_of_nonneg_right h.gap (sq_nonneg ‖err A U‖),hu,h.small,hd]
  have hp : 8375/10000+‖A‖^2 ≤ along A U ^ 2 := by
    linarith only [ht,hj,h.trace,h.first.radial]
  refine ⟨hp,?_,?_⟩
  · by_contra! hn
    linarith only [hp,sq_nonneg ‖A‖,pow_le_pow_left₀ h.proj.1 hn.le 2]
  · by_contra! hn
    linarith only [h.first.radial,hd,ht,h.yz,sq_nonneg (‖B‖-‖C‖),
      sq_nonneg ‖err A U‖,pow_le_pow_left₀ (by norm_num) hn.le 2]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
