import QubitMeasurements.Seven.OmitPrice

/-! The small positive deficit endpoint. The proof keeps the cube benchmark exact. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

theorem scalar_end {t q s L : ℝ} (hl : 0 < L) (hq : 39/20 * L ≤ q)
    (ht : 2/5*q ≤ t) (hu : t ≤ 22/1000)
    (hs : Real.sqrt 3 / 3 + 3/4*(t+q) ≤ s) :
    1 + 3/5*(t+1/9) + q + 3/8*(2*L+3*L/80) < 2*price t*s := by
  have hn : 0 ≤ q := by linarith only [hl,hq]
  have hp : 0 ≤ t := by linarith only [ht,hn]
  have hp' : 0 ≤ price t := by linarith only [(price_est hp hu).1]
  have hh := mul_le_mul_of_nonneg_left hs hp'
  unfold price at hh ⊢
  linarith only [hl,hq,ht,hh,mul_le_mul_of_nonneg_right root_bounds.1 hp,
    mul_le_mul_of_nonneg_right root_bounds.1 hn,
    mul_le_mul_of_nonneg_right hu hp,mul_le_mul_of_nonneg_right hu hn,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

variable {z : Fin 7 → V3}

theorem small_filter (x : Omissions.Input z) (hd : D z ≤ 1/10000000) :
    normSum z < benchmark := by
  by_contra! hl
  obtain ⟨h,k,j⟩ := prepare x hl hd
  have hq : 39/20 * D z ≤ excess z := by
    unfold excess
    linarith only [tiny x hl hd]
  have hn : 0 ≤ excess z := by linarith only [hq,paid_pos x]
  have ht := shift_lower x hl hn
  have hp : 0 ≤ shift z := by linarith only [ht,hn]
  have hu : shift z ≤ 22/1000 := by unfold shift S; linarith only [h.upper]
  have hs := lengths_lower x hl
  have hr := scalar_end (paid_pos x) hq ht hu hs
  have hv : 577/1000 ≤ lengths z := by linarith only [hs,root_bounds.1,hp,hn]
  unfold lengths at hv hr
  have h0 := h.cost hp rfl hv
  have h1 := k.cost hp (by unfold shift S; ring) (by linarith only [hv])
  have h2 := j.cost hp (by unfold shift S; ring) (by linarith only [hv])
  have hm : 2*Z z = 1 + S z + excess z := by
    unfold excess
    linarith only [mass x]
  unfold Z S at hm
  unfold shift S at hr h0 h1 h2
  unfold D at h0 h1 h2 hr
  linarith only [hr,hm,h0,h1,h2]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
