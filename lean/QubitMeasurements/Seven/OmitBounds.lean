import QubitMeasurements.Seven.OmitAggregate

/-! Analytic bounds on the entire competition domain, obtained from two support squares. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

theorem support (X Y : V3) {k : ℝ} (hk : 0 < k) :
    2 * inner ℝ X Y ≤ k * ‖X‖^2 + ‖Y‖^2 / k := by
  have ht := sq_nonneg ‖k • X - Y‖
  rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hk.le,real_inner_smul_left] at ht
  field_simp
  linarith only [ht]

variable {z : Fin 7 → V3}

theorem tangent (x : Omissions.Input z) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    1 + 4*S z ≤ (1+k+r)*‖axes z‖^2 + (1+1/k)*‖common z‖^2 + 4/r := by
  have hh := support (axes z) (common z) hk
  have he := support (axes z) (allU z - common z) hr
  have hu : ‖allU z - common z‖^2 = 4 := (body x).first
  rw [hu,inner_sub_right,projection x] at he
  rw [add_mul (1:ℝ) (1/k),one_mul,div_mul_eq_mul_div,one_mul]
  linarith only [he,hh,sum_norm z,mass x]

theorem envelope (x : Omissions.Input z) (hl : benchmark ≤ normSum z) :
    0 < D z ∧ D z < 149/10000 ∧ S z < 153/1000 := by
  have hb := budget x hl
  refine ⟨paid_pos x,?_,?_⟩
  · have ht := tangent x (k:=418/1000) (r:=400/67) (by norm_num) (by norm_num)
    linarith only [hb,ht,sum_norm z,sq_nonneg ‖common z‖,sq_nonneg ‖axes z‖]
  · have ht := tangent x (k:=18/100) (r:=50/9) (by norm_num) (by norm_num)
    linarith only [hb,ht,sq_nonneg ‖common z‖,sq_nonneg ‖axes z‖]

theorem cap_filter (x : Omissions.Input z) (h : 149/10000 ≤ D z ∨ 153/1000 ≤ S z) :
    normSum z < benchmark := by
  by_contra! hl
  have he := envelope x hl
  exact h.elim he.2.1.not_ge he.2.2.not_ge

end

end QubitSettings.Seven.Census.Thirteen.Omissions
