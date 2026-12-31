import QubitMeasurements.Seven.OmitRequired

/-! Combine the three transverse error bounds before using an upper bound for the lengths. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def deviation (x : Fin 7 → V3) :=
  ‖err (x 0) (P x)‖^2 + ‖err (x 1) (Q x)‖^2 + ‖err (x 2) (T x)‖^2

structure Window (x : Fin 7 → V3) (R M : ℝ) : Prop where
  block : Block (x 0) (x 1) (x 2) (P x) (Q x) (T x)
    (-inner ℝ (x 1) (x 2)) (-inner ℝ (x 2) (x 0)) (-inner ℝ (x 0) (x 1)) R
  first : ‖x 0‖ ≤ M
  second : ‖x 1‖ ≤ M
  third : ‖x 2‖ ≤ M

variable {x : Fin 7 → V3} {R M k G : ℝ}

theorem Zone.window (h : Zone x) : Window x 47 (31/100) := by
  obtain ⟨hm,hl⟩ := h.sum
  unfold S at hm hl
  unfold lengths at hl
  refine ⟨h.block,(control_lengths hm hl).2.1,?_,?_⟩
  · exact (control_lengths (a:=‖x 1‖) (b:=‖x 2‖) (c:=‖x 0‖)
      (by linarith only [hm]) (by linarith only [hl])).2.1
  · exact (control_lengths (a:=‖x 2‖) (b:=‖x 0‖) (c:=‖x 1‖)
      (by linarith only [hm]) (by linarith only [hl])).2.1

theorem Window.error (w : Window x R M) :
    (1-R*D x)*deviation x ≤ (242+2*R^2)*D x^2 := by
  unfold D deviation
  linarith only [w.block.error,w.block.turn.error,w.block.turn.turn.error]

theorem Window.sum (w : Window x R M) :
    totalCharge x ≤ 10/9*M*(2*D x+deviation x) := by
  have aux {A U : V3} {d : ℝ} (ha : ‖A‖ ≤ M) (hd : 0 < d) :
      charge A U d ≤ 10/9*M*(2*d+‖err A U‖^2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) (by positivity)
  unfold totalCharge D deviation
  linarith only [aux (U:=P x) w.first w.block.first.paid,
    aux (U:=Q x) w.second w.block.second.paid,aux (U:=T x) w.third w.block.third.paid]

theorem Zone.improve (h : Zone x) (w : Window x R M) (hd : D x ≤ k) (hG : 0 ≤ G)
    (hc : (242+2*R^2)*k ≤ (1-R*k)*G) :
    13/100*variance x + 64/100*spread x ≤
      (10/9*M*(2+G)+17*k-84/100)*D x := by
  have hp := paid_pos h.input
  have hr : 0 ≤ R := by linarith only [w.block.scale]
  have hm := (norm_nonneg _).trans w.first
  have hv : deviation x ≤ G*D x := by
    have hh : 0 < 1-R*D x := by
      have hu := w.block.gap
      unfold D
      linarith only [hu]
    apply le_of_mul_le_mul_left _ hh
    have ht := mul_le_mul_of_nonneg_left hd (show 0 ≤ 242+2*R^2 by positivity)
    linarith only [w.error,mul_le_mul_of_nonneg_right (ht.trans hc) hp.le,
      mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg hr hG) hp.le)]
  linarith only [h.required,w.sum,mul_le_mul_of_nonneg_left hv hm,
    mul_le_mul_of_nonneg_right hd hp.le]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
