import QubitMeasurements.Seven.ThirdPoleMove

/-! A test direction tangent to the new contact. The side constraint selects the smaller of two prices. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open SharedAxis (N D grad left right coupling payment)

variable {w : Fin 11 → ℝ}

def sideCost (x : Fin 7 → V3) := inner ℝ (N x) (x 5)
def price (x : Fin 7 → V3) := ‖x 1‖ * (‖x 0‖ - ‖x 1‖)
def edge (x : Fin 7 → V3) := min (right x) (‖x 5‖^2 * left x / sideCost x)

theorem Expansion.prices (h : Expansion x w) :
    inner ℝ (N x+D x) (x 1) = ‖x 1‖^2 + 2*right x ∧
    inner ℝ (N x-D x) (x 1) = ‖x 1‖^2 + 2*left x := by
  have ht : inner ℝ (D x) (x 1) = right x - left x := by
    rw [D,real_inner_comm,inner_add_right,h.entries.g12,h.entries.g13,
      h.entries.cross.1,h.entries.cross.2]
    ring
  rw [inner_add_left,inner_sub_left,← SharedAxis.center,h.toInput.center_eq,ht]
  constructor <;> ring

theorem Expansion.side_face (h : Expansion x w) :
    inner ℝ (N x + D x) (x 5) = ‖x 5‖^2 ∧
    inner ℝ (N x - D x) (x 5) = 2*sideCost x - ‖x 5‖^2 := by
  have ht := h.third.2.2
  rw [row2,inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq] at ht
  rw [inner_add_left] at ht
  rw [inner_add_left,inner_sub_left,sideCost]
  constructor <;> linarith only [ht]

theorem Expansion.fifth (h : Expansion x w) : 0 < ‖x 5‖^2 := by
  apply pow_pos
  apply norm_pos_iff.mpr
  intro he
  have hu := h.side
  rw [he,inner_zero_right] at hu
  exact lt_irrefl _ hu

theorem Expansion.side_pos (h : Expansion x w) : 0 < sideCost x := by
  have ht := h.side_face.1
  rw [inner_add_left,D,inner_add_left,h.entries.g25,h.entries.g35] at ht
  unfold sideCost
  linarith only [ht,h.fifth,h.pos 1,h.pos 5,h.pos 10]

theorem Expansion.edge_pos (h : Expansion x w) : 0 < edge x :=
  lt_min h.cross_pos.2 (div_pos (mul_pos h.fifth h.cross_pos.1) h.side_pos)

set_option maxHeartbeats 1200000 in
theorem Expansion.bid (h : Expansion x w) (ho : normSum x = R 7)
    {u : ℝ} (hn : u ≤ right x) (hs : u * sideCost x ≤ ‖x 5‖^2 * left x) :
    u * (‖x 5‖^2 * coupling x + ‖x 0‖^2 * right x) ≤
      ‖x 5‖^2 * coupling x * price x := by
  let v := (u*‖x 5‖^2 + ‖x 5‖^2*‖x 1‖^2) • x 0 +
    (‖x 0‖^2*u) • x 5 - (‖x 0‖^2*‖x 5‖^2) • x 1
  have hp : inner ℝ (N x+D x) v ≤ 0 := by
    unfold v
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,h.toInput.projections.1,h.prices.1,h.side_face.1]
    linarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg (sq_nonneg ‖x 0‖) h.fifth.le)]
  have hm : inner ℝ (N x-D x) v ≤ 0 := by
    unfold v
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,h.toInput.projections.2.1,h.prices.2,h.side_face.2]
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg ‖x 0‖)]
  have he : inner ℝ (row x 2) v = 0 := by
    unfold v
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,h.third.1,h.third.2.1,h.third.2.2]
    ring
  have ht := h.closed ho hp hm he.le
  have h0 : inner ℝ (grad x) (x 0) = ‖x 0‖ * coupling x := by
    rw [grad,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,real_inner_comm (x 0) (x 1),coupling,payment]
    ring
  have h1 : inner ℝ (grad x) (x 1) = ‖x 1‖ * coupling x := by
    rw [grad,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,coupling,payment]
    ring
  have h5 : inner ℝ (grad x) (x 5) = ‖x 0‖ * right x := by
    rw [grad,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      h.entries.g05,h.entries.g15,h.entries.cross.2, mul_zero,zero_add]
  unfold v at ht
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,h0,h1,h5] at ht
  apply le_of_mul_le_mul_left _ h.lengths.1
  unfold price
  linarith only [ht]

theorem Expansion.tangent (h : Expansion x w) (ho : normSum x = R 7) :
    edge x * (‖x 5‖^2 * coupling x + ‖x 0‖^2 * right x) ≤
      ‖x 5‖^2 * coupling x * price x :=
  h.bid ho (min_le_left _ _) ((le_div_iff₀ h.side_pos).mp (min_le_right _ _))

theorem Expansion.shorter (h : Expansion x w) (ho : normSum x = R 7) : ‖x 1‖ < ‖x 0‖ := by
  have hk : 0 ≤ coupling x := by
    unfold coupling payment
    linarith only [abs_real_inner_le_norm (x 0) (x 1),neg_le_abs (inner ℝ (x 0) (x 1))]
  have hv := mul_nonneg h.fifth.le hk
  have ht := (mul_pos h.edge_pos
    (add_pos_of_nonneg_of_pos hv (mul_pos (pow_pos h.lengths.1 2) h.cross_pos.2))).trans_le
      (h.tangent ho)
  have hp : 0 < price x := pos_of_mul_pos_right ht hv
  exact sub_pos.mp (pos_of_mul_pos_right hp h.lengths.2.le)

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
