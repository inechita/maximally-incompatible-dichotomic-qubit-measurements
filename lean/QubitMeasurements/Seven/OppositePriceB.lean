import QubitMeasurements.Seven.OppositePriceA2

/-! Lower supports for the paired errors from integer Gram tests. Each row is a vector of coefficients in the order A, B, C, K, L, M, N. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

set_option maxHeartbeats 4000000 in
theorem Candidate.pB_base (h : Candidate x) :
    2*D x ≤ 4*pB x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 3 4 2 (-4) 2 0 (-1),
    h.rel.psd 11 13 6 (-12) 7 (-1) (-2),
    h.rel.psd 4 (-1) (-8) 8 (-2) (-4) (-7),
    h.rel.psd 2 2 2 (-1) (-2) (-4) (-2),
    h.rel.psd 0 3 (-4) 6 (-7) (-3) (-8),
    h.rel.psd 4 4 3 (-3) 1 (-1) (-2),
    h.rel.psd 3 2 (-1) (-2) 3 4 (-1),
    h.rel.psd 1 2 4 (-3) (-1) (-1) 2,
    h.rel.psd 8 5 (-3) 0 2 (-1) (-8),
    h.rel.psd 2 1 2 (-4) 2 1 2,
    h.rel.psd 1 1 3 0 (-3) (-4) (-1),
    h.rel.psd 6 3 3 (-7) 8 6 5,
    h.rel.psd 8 7 3 (-2) (-3) (-6) (-6)]

set_option maxHeartbeats 4000000 in
theorem Candidate.pB_tilted (h : Candidate x) :
    6976/1000*D x - 1932/1000*(S x-1/9) - 2208/1000*‖common x‖^2 ≤ 4*pB x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  rw [h.rel.common_sq]
  unfold S Tb weights
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 8 3 8 (-4) (-1) (-5) (-1),
    h.rel.psd 2 3 2 0 (-3) (-4) (-4),
    h.rel.psd 7 9 8 0 (-12) (-14) (-14),
    h.rel.psd 2 2 3 (-4) 2 1 1,
    h.rel.psd 3 3 7 (-8) 3 1 3,
    h.rel.psd 3 4 1 0 (-3) (-3) (-4),
    h.rel.psd 6 2 (-7) 0 8 5 (-4),
    h.rel.psd 0 0 0 5 (-6) (-8) (-5),
    h.rel.psd 1 (-1) (-1) (-9) 12 16 9,
    h.rel.psd 8 5 4 (-6) 1 (-4) (-1),
    h.rel.psd 2 3 (-4) 2 2 2 (-4),
    h.rel.psd 4 4 3 (-4) 2 1 1,
    h.rel.psd 8 7 5 (-7) 3 2 1,
    h.rel.psd 6 10 (-2) 5 (-9) (-10) (-17)]

set_option maxHeartbeats 4000000 in
theorem Candidate.qB_base (h : Candidate x) :
    2*D x ≤ 4*qB x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 2 2 (-2) (-2) 4 3 (-1),
    h.rel.psd 3 3 4 (-3) (-1) (-1) 0,
    h.rel.psd 9 16 4 (-11) 11 9 0,
    h.rel.psd 4 0 0 8 (-13) (-17) (-13),
    h.rel.psd 8 6 8 (-7) 2 (-1) (-2),
    h.rel.psd 15 15 (-5) (-1) 2 (-3) (-17),
    h.rel.psd 7 8 10 (-17) 11 10 11,
    h.rel.psd 2 0 2 1 (-4) (-4) (-3),
    h.rel.psd 4 3 0 (-2) 2 1 (-2),
    h.rel.psd 8 7 0 (-5) 5 1 (-4),
    h.rel.psd 0 1 (-4) 1 2 2 (-2),
    h.rel.psd 1 3 (-8) 1 5 4 (-3),
    h.rel.psd 4 5 5 (-8) 7 5 5,
    h.rel.psd 8 8 2 (-1) (-3) (-5) (-8)]

set_option maxHeartbeats 4000000 in
theorem Candidate.qB_tilted (h : Candidate x) :
    6976/1000*D x - 1932/1000*(S x-1/9) - 2208/1000*‖common x‖^2 ≤ 4*qB x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  rw [h.rel.common_sq]
  unfold S Tb weights
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 0 0 12 (-5) (-5) (-5) 5,
    h.rel.psd 4 10 2 (-11) 9 14 6,
    h.rel.psd 1 4 (-4) (-6) 15 13 5,
    h.rel.psd 12 16 15 (-10) (-5) (-6) (-8),
    h.rel.psd 0 1 (-9) 13 (-13) (-12) (-16),
    h.rel.psd 4 3 (-2) (-1) 2 0 (-4),
    h.rel.psd 7 6 (-3) (-1) 3 0 (-8),
    h.rel.psd 1 (-2) 2 5 (-7) (-8) (-6),
    h.rel.psd 7 8 3 (-8) 4 3 0,
    h.rel.psd 2 2 (-3) 2 (-1) (-1) (-4),
    h.rel.psd 4 3 3 (-1) (-2) (-3) (-3),
    h.rel.psd 4 7 (-8) 0 6 5 (-6),
    h.rel.psd 1 2 3 (-4) 2 3 3,
    h.rel.psd 2 3 6 (-8) 5 6 7]

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
