import QubitMeasurements.Seven.OmitZone

/-! Normalize the three axes. Each off-diagonal entry is charged once to its own omission. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def axis (A : V3) := ‖A‖⁻¹ • A

variable {A B C : V3} {d e f R : ℝ}

theorem axis_unit (ha : 1 ≤ 11*‖A‖) : ‖axis A‖ = 1 := by
  have ha' : 0 < ‖A‖ := by linarith
  rw [axis,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ ha'.ne']

theorem axis_bound (ha : 1 ≤ 11*‖A‖) (hb : 1 ≤ 11*‖B‖)
    (hd : 0 ≤ d) (hr : 1 ≤ R*(‖A‖*‖B‖)) (he : inner ℝ A B = -d) :
    |inner ℝ (axis A) (axis B)| ≤ R*d := by
  have ha' : 0 < ‖A‖ := by linarith
  have hb' : 0 < ‖B‖ := by linarith
  rw [axis,axis,real_inner_smul_left,real_inner_smul_right,he,abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < ‖A‖⁻¹),abs_of_pos (by positivity : 0 < ‖B‖⁻¹),
    abs_neg,abs_of_nonneg hd]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hr hd]

theorem cross_bound {v : ℝ} (hv : |v| ≤ d) (x y : ℝ) :
    |2*x*y*v| ≤ d*(x^2+y^2) := by
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hd := (abs_nonneg v).trans hv
  have hh : 2 * |x| * |y| ≤ x^2+y^2 := by
    linarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  rw [mul_comm _ |v|]
  exact mul_le_mul hv hh (by positivity) hd

theorem unit_bounds (ha : ‖A‖=1) (hb : ‖B‖=1) (hc : ‖C‖=1)
    (hd : |inner ℝ B C| ≤ d) (he : |inner ℝ C A| ≤ e) (hf : |inner ℝ A B| ≤ f)
    (x y z : ℝ) :
    |‖combination A B C x y z‖^2 - (x^2+y^2+z^2)| ≤ (d+e+f)*(x^2+y^2+z^2) := by
  simp only [combination,norm_add_sq_real,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ha,hb,hc]
  rw [real_inner_comm] at he
  obtain ⟨hd1,hd2⟩ := abs_le.mp (cross_bound hd y z)
  obtain ⟨he1,he2⟩ := abs_le.mp (cross_bound he z x)
  obtain ⟨hf1,hf2⟩ := abs_le.mp (cross_bound hf x y)
  rw [abs_le]
  constructor <;> linarith only [hd1,hd2,he1,he2,hf1,hf2,
    mul_nonneg ((abs_nonneg _).trans hd) (sq_nonneg x),
    mul_nonneg ((abs_nonneg _).trans he) (sq_nonneg y),
    mul_nonneg ((abs_nonneg _).trans hf) (sq_nonneg z)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
