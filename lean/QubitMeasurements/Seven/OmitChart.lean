import QubitMeasurements.Seven.OmitRoot

/-! Recover each positive sheet directly from the three retained corners. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {A B C U V W : V3}

theorem chart (h : Face A B C U (-inner ℝ B C)) (k : Face B C A V (-inner ℝ C A))
    (j : Face C A B W (-inner ℝ A B)) : Sheet (record A B C) (inner ℝ A U) := by
  have hr : ‖U‖^2 = 1 - ‖B‖^2 - ‖C‖^2 - 2*(-inner ℝ B C) := by linarith only [h.radial]
  have ht := mixed A B C U U
  have he : dots A B C U = ⟨inner ℝ A U,-inner ℝ B C,-inner ℝ B C⟩ := by
    unfold dots
    rw [real_inner_comm U B,real_inner_comm U C,h.next,h.last]
  rw [he,real_inner_self_eq_norm_sq,hr] at ht
  refine solve (g := record A B C) (sq_nonneg ‖A‖) (sq_nonneg ‖B‖) (sq_nonneg ‖C‖) h.paid k.paid j.paid
    (area_pos h) (area_pos k) (area_pos j) ?_ ?_ ht
  · simp only [record]; linarith only [hr,sq_nonneg ‖U‖]
  · have hf := h.flip
    rw [inner_add_right,inner_add_right,real_inner_comm C A] at hf
    simp only [record]
    linarith only [hf]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
