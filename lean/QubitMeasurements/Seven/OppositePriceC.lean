import QubitMeasurements.Seven.OppositePriceB

/-! Lower supports for the paired errors from integer Gram tests. Each row is a vector of coefficients in the order A, B, C, K, L, M, N. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

set_option maxHeartbeats 4000000 in
theorem Candidate.pC_base (h : Candidate x) :
    2*D x ≤ 4*pC x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 0 0 1 0 (-1) 0 0,
    h.rel.psd 0 1 0 0 0 1 0,
    h.rel.psd 6 8 6 (-6) (-5) 0 (-8),
    h.rel.psd 8 7 3 (-8) 7 0 (-7),
    h.rel.psd 1 (-2) 1 1 0 (-4) (-2),
    h.rel.psd 3 1 (-3) (-3) 4 4 1,
    h.rel.psd 1 4 4 (-3) 0 1 0,
    h.rel.psd 2 7 8 (-5) 0 3 (-1),
    h.rel.psd 1 0 1 0 (-1) (-4) (-1),
    h.rel.psd 1 1 2 0 (-2) (-3) (-4),
    h.rel.psd 4 3 2 (-7) 8 7 3,
    h.rel.psd 7 6 4 (-14) 15 14 6,
    h.rel.psd 8 4 8 (-4) (-2) (-7) (-6)]

set_option maxHeartbeats 4000000 in
theorem Candidate.pC_tilted (h : Candidate x) :
    6976/1000*D x - 1932/1000*(S x-1/9) - 2208/1000*‖common x‖^2 ≤ 4*pC x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  rw [h.rel.common_sq]
  unfold S Tb weights
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 2 3 2 (-2) (-2) 0 (-3),
    h.rel.psd 1 0 2 0 (-1) (-4) (-1),
    h.rel.psd 4 (-1) 4 (-13) 11 7 11,
    h.rel.psd 4 (-5) 5 2 (-3) (-8) (-3),
    h.rel.psd 0 0 1 1 (-4) (-3) (-2),
    h.rel.psd 1 0 3 4 (-14) (-10) (-6),
    h.rel.psd 7 4 11 0 (-11) (-15) (-4),
    h.rel.psd 2 2 (-1) 0 (-1) (-2) (-4),
    h.rel.psd 5 4 (-2) 1 (-2) (-4) (-8),
    h.rel.psd 2 3 4 (-3) 1 1 1,
    h.rel.psd 6 10 15 (-10) 2 4 2,
    h.rel.psd 1 0 1 1 (-2) (-3) (-4),
    h.rel.psd 13 11 7 (-16) 8 7 (-3),
    h.rel.psd 1 2 4 0 (-3) (-3) (-3),
    h.rel.psd 8 (-1) 2 (-6) 7 (-3) (-1)]

set_option maxHeartbeats 4000000 in
theorem Candidate.qC_base (h : Candidate x) :
    2*D x ≤ 4*qC x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 0 0 1 0 0 0 0,
    h.rel.psd 0 1 (-4) 3 (-3) (-1) (-4),
    h.rel.psd 3 3 0 (-1) (-2) (-3) (-4),
    h.rel.psd 7 6 1 (-2) (-4) (-6) (-8),
    h.rel.psd 11 11 1 (-2) (-7) (-11) (-13),
    h.rel.psd 0 2 2 (-2) 0 2 1,
    h.rel.psd 6 8 2 (-5) (-8) 6 (-4),
    h.rel.psd 2 (-1) (-7) 14 (-11) (-12) (-6),
    h.rel.psd 1 0 0 (-2) 8 4 2,
    h.rel.psd 3 4 4 (-3) (-1) 1 (-1),
    h.rel.psd 1 3 0 (-3) 3 8 0,
    h.rel.psd 11 10 (-11) 3 (-4) (-4) (-15),
    h.rel.psd 3 2 3 (-4) 4 3 1]

set_option maxHeartbeats 4000000 in
theorem Candidate.qC_tilted (h : Candidate x) :
    6976/1000*D x - 1932/1000*(S x-1/9) - 2208/1000*‖common x‖^2 ≤ 4*qC x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  rw [h.rel.common_sq]
  unfold S Tb weights
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 0 0 1 0 0 (-1) 0,
    h.rel.psd 1 1 1 (-1) 0 0 (-1),
    h.rel.psd 0 0 0 2 (-4) (-3) (-2),
    h.rel.psd 1 (-1) 0 (-5) 12 8 5,
    h.rel.psd 2 1 (-13) 9 (-8) (-4) (-8),
    h.rel.psd 2 4 3 (-2) (-2) (-2) (-1),
    h.rel.psd 1 (-2) 7 (-5) 4 3 8,
    h.rel.psd 5 8 2 (-3) 0 2 (-4),
    h.rel.psd 0 1 (-8) 2 4 5 (-3),
    h.rel.psd 8 8 6 (-7) 4 5 (-2),
    h.rel.psd 10 5 (-3) 6 (-7) (-15) (-16),
    h.rel.psd 0 5 (-3) 6 (-8) (-7) (-7),
    h.rel.psd 7 7 8 (-8) (-1) 0 (-3)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
