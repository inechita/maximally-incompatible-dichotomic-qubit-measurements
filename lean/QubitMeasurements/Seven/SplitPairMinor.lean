import QubitMeasurements.Seven.SplitPairFrame

/-! A signed rank bound in an orthogonal frame with a nonzero correction. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 10 → ℝ}

def height (x : Fin 7 → V3) (i : Fin 7) := inner ℝ (hsum x) (x i)

theorem Expansion.resolve (h : Expansion x w) (i j : Fin 7) :
    ‖x 6‖^2 * (‖hsum x‖^2 * (‖z x‖^2 * inner ℝ (x i) (x j) -
        inner ℝ (z x) (x i) * inner ℝ (z x) (x j)) -
      ‖z x‖^2 * height x i * height x j) =
      ‖z x‖^2 * ‖hsum x‖^2 * (inner ℝ (x 6) (x i) * inner ℝ (x 6) (x j)) := by
  obtain ⟨ha,hb,hc,_⟩ := h.entries.frame
  have hr := Rectangle.resolve_three ha hb hc (x i) (x j)
  unfold height
  linarith only [hr]

theorem Expansion.below (h : Expansion x w) {i j : Fin 7}
    (hp : 0 < inner ℝ (x 6) (x i) * inner ℝ (x 6) (x j)) :
    ‖z x‖^2 * height x i * height x j < ‖hsum x‖^2 * (‖z x‖^2 * inner ℝ (x i) (x j) -
      inner ℝ (z x) (x i) * inner ℝ (z x) (x j)) := by
  obtain ⟨ha,hb,hc⟩ := h.axes
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ hb.le
  rw [h.resolve]
  exact mul_pos (mul_pos ha hc) hp

theorem Expansion.above (h : Expansion x w) {i j : Fin 7}
    (hp : inner ℝ (x 6) (x i) * inner ℝ (x 6) (x j) < 0) :
    ‖hsum x‖^2 * (‖z x‖^2 * inner ℝ (x i) (x j) -
      inner ℝ (z x) (x i) * inner ℝ (z x) (x j)) < ‖z x‖^2 * height x i * height x j := by
  obtain ⟨ha,hb,hc⟩ := h.axes
  apply sub_neg.mp
  apply lt_of_mul_lt_mul_left _ hb.le
  rw [mul_zero,h.resolve]
  exact mul_neg_of_pos_of_neg (mul_pos ha hc) hp

theorem Expansion.heights (h : Expansion x w) : 0 < height x 2 ∧ 0 < height x 3 := by
  have e := h.entries
  constructor
  · rw [height,real_inner_comm,hsum,inner_add_right,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,e.g23,e.g24,e.g25]
    exact add_pos (add_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) h.left_pos)
      h.gap_pos) h.west_pos
  · rw [height,real_inner_comm,hsum,inner_add_right,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,real_inner_comm (x 2) (x 3),e.g23,e.g34,e.g35]
    exact add_pos (add_pos (add_pos_of_pos_of_nonneg h.left_pos (sq_nonneg _))
      h.east_pos) h.loss_pos

/-- The cross product of the four projected heights cancels.
The strict gap and the new loss occur on the same side of the resulting bound. -/
theorem minor_bound {M H C D E F X Y J K : ℝ} (hm : 0 < M) (hh : 0 < H)
    (hc : 0 < C) (hd : 0 < D) (hx : 0 < X) (hy : 0 < Y) (hj : 0 < J) (hk : 0 < K)
    (hcd : M*C*D < H*(M*X - (-(X+J))*X))
    (hef : M*E*F < H*(M*Y - (Y+J)*(-Y)))
    (hce : H*(M*J - (-(X+J))*(Y+J)) < M*C*E)
    (hdf : H*(M*K - X*(-Y)) < M*D*F) :
    (X*Y-J*K)*(M+X+Y+J) > X*Y*K := by
  have hp : 0 < H*(M*J - (-(X+J))*(Y+J)) := by
    rw [neg_mul,sub_neg_eq_add]
    positivity
  have hq : 0 < H*(M*K - X*(-Y)) := by
    rw [mul_neg,sub_neg_eq_add]
    positivity
  have he := pos_of_mul_pos_right (hp.trans hce) (mul_pos hm hc).le
  have hf := pos_of_mul_pos_right (hq.trans hdf) (mul_pos hm hd).le
  have h1 := mul_lt_mul_of_pos_right hce hq
  have h2 := mul_lt_mul_of_pos_left hdf (hp.trans hce)
  have h3 := mul_lt_mul_of_pos_left hef (mul_pos (mul_pos hm hc) hd)
  have h4 := mul_lt_mul_of_pos_right hcd ((mul_pos (mul_pos hm he) hf).trans hef)
  apply lt_of_mul_lt_mul_left _ (mul_pos (pow_pos hh 2) hm).le
  linarith only [h1,h2,h3,h4]

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
