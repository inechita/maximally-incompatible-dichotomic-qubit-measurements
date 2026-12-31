import QubitMeasurements.Seven.OmitRow

/-! The directed projections in the all-negative omission mode. Each positive cap flip selects the nonnegative branch. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def coeff (A P : V3) := inner ℝ A P / ‖A‖^2
def err (A P : V3) := P - coeff A P • A
def along (A P : V3) := coeff A P * ‖A‖

theorem axial {A P : V3} (ha : 0 < ‖A‖) :
    inner ℝ A (err A P) = 0 ∧ inner ℝ A P = ‖A‖ * along A P ∧
    along A P ^ 2 + ‖err A P‖^2 = ‖P‖^2 := by
  have he : coeff A P * ‖A‖^2 = inner ℝ A P := div_mul_cancel₀ _ (by positivity)
  refine ⟨?_,?_,?_⟩
  · unfold err
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,sub_self]
  · unfold along
    linarith only [he]
  · unfold err along
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm A P,
      norm_smul, Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
    linarith only [congrArg (fun z => coeff A P * z) he]

structure Tight (A B C U : V3) (d L : ℝ) : Prop extends Face A B C U d where
  minA : 77/1000 ≤ ‖A‖
  minB : 77/1000 ≤ ‖B‖
  minC : 77/1000 ≤ ‖C‖
  upper : ‖A‖^2 + ‖B‖^2 + ‖C‖^2 ≤ 133/1000
  nextA : inner ℝ A B ≤ 0
  lastA : inner ℝ C A ≤ 0
  total : L = d - inner ℝ A B - inner ℝ C A
  small : L ≤ 1/10000000

variable {A B C U : V3} {d L : ℝ}

theorem Tight.branch (h : Tight A B C U d L) :
    0 ≤ coeff A U ∧ coeff A U ≤ 13 ∧ 0 ≤ along A U ∧ ‖U‖ ≤ 1 := by
  have ha : 0 < ‖A‖ := by linarith only [h.minA]
  have hx := h.flip
  rw [inner_add_right,inner_add_right,real_inner_comm C A] at hx
  have he : 0 ≤ inner ℝ A U := by linarith only [hx,h.nextA,h.lastA,sq_nonneg ‖A‖]
  have ht : ‖U‖ ≤ 1 := by nlinarith only [h.radial,h.paid,sq_nonneg ‖B‖,sq_nonneg ‖C‖]
  have hn : 0 ≤ coeff A U := div_nonneg he (sq_nonneg _)
  refine ⟨hn,(div_le_iff₀ (sq_pos_of_pos ha)).mpr ?_,mul_nonneg hn ha.le,ht⟩
  apply (real_inner_le_norm A U).trans
  nlinarith only [mul_le_mul_of_nonneg_left ht ha.le,
    mul_le_mul_of_nonneg_left h.minA ha.le]

theorem Tight.size (h : Tight A B C U d L) :
    85/100 ≤ ‖U‖^2 ∧ 85/100 ≤ ‖A+U‖^2 := by
  have hl : 85/100 ≤ ‖U‖^2 := by
    linarith only [h.radial,h.upper,h.total,h.small,h.nextA,h.lastA,sq_nonneg ‖A‖]
  have hv := h.flip
  rw [inner_add_right,inner_add_right,real_inner_comm C A] at hv
  rw [norm_add_sq_real]
  exact ⟨hl,by linarith only [hl,hv,h.nextA,h.lastA,sq_nonneg ‖A‖]⟩

end

end QubitSettings.Seven.Census.Thirteen.Omissions
