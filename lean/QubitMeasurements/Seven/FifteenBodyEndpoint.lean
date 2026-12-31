import QubitMeasurements.Seven.FifteenBodyFrame

/-! Strictness follows from the loss on word 7 alone. -/

namespace QubitSettings.Seven.Census.FifteenBody

open Thirteen
open SixContacts A4
open CubeWinner (face TightOn benchmark_pos)
open MarkedPair (ax body axSq bodySq eta eta_range length_bound)
noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V3} {w : Fin 7 → ℝ}

theorem Expansion.loss (h : Expansion x w) :
    MarkedPair.form (ax x) (body x) (axSq x) (bodySq x) + eta / 24 * Slack.deficit x 7 ≤ 1 := by
  have he : 0 ≤ eta := by linarith only [eta_range.1]
  have hp : 0 ≤ 5 * eta / 3 - 1 := by linarith only [eta_range.1]
  rw [h.missing]
  unfold MarkedPair.form MarkedPair.coeff
  linarith only [h.parts,mul_le_mul_of_nonneg_left h.frame_bound he,
    mul_le_mul_of_nonneg_left h.bodies hp]

theorem upper (hc : maxSignedSum x ≤ 1) (ht : TightOn x (face.erase 7)) :
    normSum x ≤ benchmark := by
  obtain ⟨w,h⟩ := expand hc ht
  have he : 0 ≤ eta / 24 := by linarith only [eta_range.1]
  have hd : 0 ≤ Slack.deficit x 7 := by
    rw [h.missing]
    exact mul_nonneg (by norm_num) (h.pos 4)
  have hu : MarkedPair.form (ax x) (body x) (axSq x) (bodySq x) ≤ 1 := by
    linarith only [h.loss,mul_nonneg he hd]
  apply le_of_sq_le_sq _ benchmark_pos.le
  exact (length_bound x).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (sq_nonneg benchmark))

theorem strict (hc : maxSignedSum x ≤ 1) (ht : TightOn x (face.erase 7))
    (hm : 0 < Slack.deficit x 7) : normSum x < benchmark := by
  obtain ⟨w,h⟩ := expand hc ht
  have he : 0 < eta / 24 := by linarith only [eta_range.1]
  have hu : MarkedPair.form (ax x) (body x) (axSq x) (bodySq x) < 1 := by
    linarith only [h.loss,mul_pos he hm]
  by_contra! ha
  have hle := pow_le_pow_left₀ benchmark_pos.le ha 2
  have hlt := mul_lt_mul_of_pos_left hu (pow_pos benchmark_pos 2)
  linarith only [length_bound x,hle,hlt]

theorem local_strict (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (face.erase 7)) :
    normSum x < benchmark := by
  obtain ⟨ht,hm⟩ := (Transport.exact_iff_strict hc _).mp he
  exact strict hc ht (hm 7 (by simp))

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark0013 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 613053263964668179))) :
    normSum x < benchmark := by
  let y := Transport.switch keyMove.σ keyMove.d (Transport.switch σ d x)
  have hr := Transport.switch_related keyMove.σ keyMove.d (Transport.switch σ d x)
  have hs := Transport.switch_related σ d x
  have hy : Transport.Exact y (face.erase 7) := by
    unfold y
    rwa [Transport.exact_switch_iff,key_binding,Transport.exact_switch_iff]
  have hp : maxSignedSum y ≤ 1 := (hr.cap.trans hs.cap).trans_le hc
  exact (hr.length.trans hs.length).symm.trans_lt (local_strict hp hy)

theorem benchmark0013_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 613053263964668179))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark0013 σ d hc ht)

theorem exclude0013 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 613053263964668179))) :
    normSum x < R 7 := (benchmark0013 σ d hc he).trans_le benchmark_le_R

theorem exclude0013_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 613053263964668179))) :
    normSum x / maxSignedSum x < R 7 :=
  (benchmark0013_ratio σ d hx he).trans_le benchmark_le_R

end

end QubitSettings.Seven.Census.FifteenBody
