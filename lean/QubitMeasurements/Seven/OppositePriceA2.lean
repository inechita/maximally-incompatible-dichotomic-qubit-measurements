import QubitMeasurements.Seven.OppositePriceA

/-! Lower supports for the paired errors from integer Gram tests. Each row is a vector of coefficients in the order A, B, C, K, L, M, N. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

set_option maxHeartbeats 4000000 in
theorem Candidate.qA_base (h : Candidate x) :
    2*D x ≤ 4*qA x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 2 2 (-2) (-2) 3 4 (-1),
    h.rel.psd 3 3 4 (-3) (-1) (-1) 0,
    h.rel.psd 16 9 4 (-11) 9 11 0,
    h.rel.psd 0 4 0 8 (-17) (-13) (-13),
    h.rel.psd 6 8 8 (-7) (-1) 2 (-2),
    h.rel.psd 15 15 (-5) (-1) (-3) 2 (-17),
    h.rel.psd 8 7 10 (-17) 10 11 11,
    h.rel.psd 0 2 2 1 (-4) (-4) (-3),
    h.rel.psd 3 4 0 (-2) 1 2 (-2),
    h.rel.psd 7 8 0 (-5) 1 5 (-4),
    h.rel.psd 1 0 (-4) 1 2 2 (-2),
    h.rel.psd 3 1 (-8) 1 4 5 (-3),
    h.rel.psd 5 4 5 (-8) 5 7 5,
    h.rel.psd 8 8 2 (-1) (-5) (-3) (-8)]

set_option maxHeartbeats 4000000 in
theorem Candidate.qA_tilted (h : Candidate x) :
    6976/1000*D x - 1932/1000*(S x-1/9) - 2208/1000*‖common x‖^2 ≤ 4*qA x := by
  have ht := h.rel.trace
  have hb := h.budget
  rw [debts_add] at ht hb ⊢
  unfold S Tb weights at ht
  unfold weights at hb
  rw [h.rel.common_sq]
  unfold S Tb weights
  linarith only [ht,hb,h.rel.d,h.rel.e,h.rel.f,
    h.rel.psd 0 0 12 (-5) (-5) (-5) 5,
    h.rel.psd 10 4 2 (-11) 14 9 6,
    h.rel.psd 4 1 (-4) (-6) 13 15 5,
    h.rel.psd 16 12 15 (-10) (-6) (-5) (-8),
    h.rel.psd 1 0 (-9) 13 (-12) (-13) (-16),
    h.rel.psd 3 4 (-2) (-1) 0 2 (-4),
    h.rel.psd 6 7 (-3) (-1) 0 3 (-8),
    h.rel.psd 2 (-1) (-2) (-5) 8 7 6,
    h.rel.psd 8 7 3 (-8) 3 4 0,
    h.rel.psd 2 2 (-3) 2 (-1) (-1) (-4),
    h.rel.psd 3 4 3 (-1) (-3) (-2) (-3),
    h.rel.psd 7 4 (-8) 0 5 6 (-6),
    h.rel.psd 2 1 3 (-4) 3 2 3,
    h.rel.psd 3 2 6 (-8) 6 5 7]

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
