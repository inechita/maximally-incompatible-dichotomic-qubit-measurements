import QubitMeasurements.Seven.TenthFrameTest

/-! The scaled Gram matrix after removing orthogonal columns 3 and 6. Every mixed two by two minor vanishes, even at repeated indices. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}


def heightGram (x : Fin 7 → V3) (i j : Fin 7) : ℝ :=
  ‖x 3‖^2 * ‖x 6‖^2 * inner ℝ (x i) (x j) -
  ‖x 6‖^2 * inner ℝ (x i) (x 3) * inner ℝ (x j) (x 3) -
  ‖x 3‖^2 * inner ℝ (x i) (x 6) * inner ℝ (x j) (x 6)

theorem height_symm (x : Fin 7 → V3) (i j : Fin 7) :
    heightGram x i j = heightGram x j i := by
  unfold heightGram
  rw [real_inner_comm (x i) (x j)]
  ring

theorem Expansion.axis_positive (h : Expansion x w) :
    0 < ‖x 3‖^2 ∧ 0 < ‖x 6‖^2 := by
  constructor
  · apply pow_pos
    apply norm_pos_iff.mpr
    intro hz
    have he := h.entries.g03
    rw [hz,inner_zero_right] at he
    exact h.strict.p56.ne he
  apply pow_pos
  apply norm_pos_iff.mpr
  intro hz
  have he := h.entries.g16
  rw [hz,inner_zero_right] at he
  exact h.strict.p32.ne he

theorem Expansion.height_nonneg (h : Expansion x w) (i : Fin 7) :
    0 ≤ heightGram x i i := by
  let b := ‖x 3‖^2
  let c := ‖x 6‖^2
  let d := inner ℝ (x i) (x 3)
  let e := inner ℝ (x i) (x 6)
  let v := (b*c) • x i - (c*d) • x 3 - (b*e) • x 6
  have hv : ‖v‖^2 = b * c * heightGram x i i := by
    unfold v heightGram
    rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_left]
    simp only [real_inner_smul_left,real_inner_smul_right, h.entries.g36,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_self_eq_norm_sq]
    unfold b c d e
    ring
  exact nonneg_of_mul_nonneg_right (hv ▸ sq_nonneg ‖v‖)
    (mul_pos h.axis_positive.1 h.axis_positive.2)

set_option maxHeartbeats 1200000 in
theorem Expansion.height_minor (h : Expansion x w) (i j k l : Fin 7) :
    heightGram x i j * heightGram x k l = heightGram x i l * heightGram x k j := by
  have hd : TiltedPair.det4
      (inner ℝ (x 3) (x 3)) (inner ℝ (x 3) (x 6)) (inner ℝ (x 3) (x j)) (inner ℝ (x 3) (x l))
      (inner ℝ (x 6) (x 3)) (inner ℝ (x 6) (x 6)) (inner ℝ (x 6) (x j)) (inner ℝ (x 6) (x l))
      (inner ℝ (x i) (x 3)) (inner ℝ (x i) (x 6)) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l))
      (inner ℝ (x k) (x 3)) (inner ℝ (x k) (x 6)) (inner ℝ (x k) (x j)) (inner ℝ (x k) (x l)) = 0 := by
    have hm := Minor.block_det x ![3,6,i,k] ![3,6,j,l]
    rw [Minor.expand] at hm
    exact hm
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (x 3) (x 6),
    h.entries.g36,real_inner_comm (x j) (x 3),real_inner_comm (x l) (x 3),
    real_inner_comm (x j) (x 6),real_inner_comm (x l) (x 6)] at hd
  unfold TiltedPair.det4 at hd
  unfold heightGram
  linear_combination (‖x 3‖^2 * ‖x 6‖^2) * hd

theorem Expansion.height_square (h : Expansion x w) (i j : Fin 7) :
    heightGram x i i * heightGram x j j = heightGram x i j ^ 2 := by
  rw [h.height_minor i i j j,height_symm x j i,sq]

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
