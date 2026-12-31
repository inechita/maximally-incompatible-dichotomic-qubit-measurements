import QubitMeasurements.Seven.OppositeGram

/-! Lower supports for the paired errors from integer Gram tests. Each row is a vector of coefficients in the order A, B, C, K, L, M, N. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

set_option maxHeartbeats 4000000 in
theorem Candidate.pA_base (h : Candidate x) :
    2*D x ≤ 4*pA x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 4 3 2 (-4) 0 2 (-1),
    h.rel.psd 13 11 6 (-12) (-1) 7 (-2),
    h.rel.psd 1 (-4) 8 (-8) 4 2 7,
    h.rel.psd 2 2 2 (-1) (-4) (-2) (-2),
    h.rel.psd 3 0 (-4) 6 (-3) (-7) (-8),
    h.rel.psd 4 4 3 (-3) (-1) 1 (-2),
    h.rel.psd 2 3 (-1) (-2) 4 3 (-1),
    h.rel.psd 2 1 4 (-3) (-1) (-1) 2,
    h.rel.psd 5 8 (-3) 0 (-1) 2 (-8),
    h.rel.psd 1 2 2 (-4) 1 2 2,
    h.rel.psd 1 1 3 0 (-4) (-3) (-1),
    h.rel.psd 3 6 3 (-7) 6 8 5,
    h.rel.psd 7 8 3 (-2) (-6) (-3) (-6)]

set_option maxHeartbeats 4000000 in
theorem Candidate.pA_tilted (h : Candidate x) :
    6976/1000*D x - 1932/1000*(S x-1/9) - 2208/1000*‖common x‖^2 ≤ 4*pA x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  rw [h.rel.common_sq]
  unfold S Tb weights
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 6 5 (-1) 4 (-5) (-4) (-8),
    h.rel.psd 0 0 11 1 (-13) (-12) (-1),
    h.rel.psd 4 5 4 (-8) 3 6 2,
    h.rel.psd 4 3 4 (-2) (-2) (-1) (-1),
    h.rel.psd 1 1 0 1 (-2) (-2) (-4),
    h.rel.psd 0 1 (-1) 5 (-15) (-8) (-7),
    h.rel.psd 8 6 7 (-7) 0 (-3) (-1),
    h.rel.psd 9 1 (-1) 6 (-9) (-15) (-16),
    h.rel.psd 3 4 (-1) (-2) 3 2 (-2),
    h.rel.psd 3 2 8 (-5) (-3) (-1) 3,
    h.rel.psd 6 4 16 (-9) (-6) (-3) 6,
    h.rel.psd 5 7 1 1 (-6) (-4) (-8),
    h.rel.psd 3 4 2 (-4) 2 3 1]

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
