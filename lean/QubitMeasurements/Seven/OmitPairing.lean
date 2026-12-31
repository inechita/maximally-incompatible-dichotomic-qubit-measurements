import QubitMeasurements.Seven.OmitTransverse

/-! Control the common vector by the three body projections. A pairing with the normalized axes gives a direct lower frame estimate. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {A B C U V W : V3} {d e f R : ℝ}

theorem pair_charge {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 11*d)
    (hq : 0 ≤ q ∧ q ≤ 11*d) (x y z : ℝ) :
    -(11*d)*(x^2+y^2+z^2) ≤ y*x*p + z*x*q := by
  have hd : 0 ≤ d := by linarith only [hp.1,hp.2]
  linarith only [mul_nonneg hp.1 (sq_nonneg (x+y)),mul_nonneg hq.1 (sq_nonneg (x+z)),
    mul_le_mul_of_nonneg_right hp.2 (add_nonneg (sq_nonneg x) (sq_nonneg y)),
    mul_le_mul_of_nonneg_right hq.2 (add_nonneg (sq_nonneg x) (sq_nonneg z)),
    mul_nonneg hd (sq_nonneg y),mul_nonneg hd (sq_nonneg z)]

theorem Block.pairing (h : Block A B C U V W d e f R) (x y z : ℝ) :
    867/1000*(x^2+y^2+z^2) ≤
      inner ℝ (combination (axis A) (axis B) (axis C) x y z) (combination U V W x y z) := by
  have hd := pair_charge (axis_dot h.y h.first.paid.le h.first.next)
    (axis_dot h.z h.first.paid.le h.first.last) x y z
  have he := pair_charge (axis_dot h.z h.second.paid.le h.second.next)
    (axis_dot h.x h.second.paid.le h.second.last) y z x
  have hf := pair_charge (axis_dot h.x h.third.paid.le h.third.next)
    (axis_dot h.y h.third.paid.le h.third.last) z x y
  simp only [combination,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,h.proj.2.2,h.turn.proj.2.2,h.turn.turn.proj.2.2]
  linarith only [hd,he,hf,mul_le_mul_of_nonneg_right h.high (sq_nonneg x),
    mul_le_mul_of_nonneg_right h.turn.high (sq_nonneg y),
    mul_le_mul_of_nonneg_right h.turn.turn.high (sq_nonneg z),
    mul_le_mul_of_nonneg_right h.small
      (show 0 ≤ x^2+y^2+z^2 by positivity)]

theorem Block.coercive (h : Block A B C U V W d e f R) : Stable U V W (65/100) := by
  intro x y z
  have hu := support (combination (axis A) (axis B) (axis C) x y z)
    (combination U V W x y z) (k:=3/4) (by norm_num)
  linarith only [hu,h.pairing x y z,(abs_le.mp (h.near x y z)).2,
    mul_le_mul_of_nonneg_right h.gap (show 0 ≤ x^2+y^2+z^2 by positivity),
    sq_nonneg x,sq_nonneg y,sq_nonneg z]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
