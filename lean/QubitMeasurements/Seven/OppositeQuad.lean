import QubitMeasurements.Seven.OppositeData

/-! Expand a signed contact and an arbitrary real combination in the original seven columns. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def quad (x : Fin 7 → V3) (a b c k l m n : ℝ) :=
  ‖x 0‖^2*a^2+‖x 1‖^2*b^2+‖x 2‖^2*c^2+‖x 3‖^2*k^2+‖x 4‖^2*l^2+‖x 5‖^2*m^2+‖x 6‖^2*n^2 +
  2*((inner ℝ (x 0) (x 1))*a*b +
    (inner ℝ (x 0) (x 2))*a*c +
    (inner ℝ (x 0) (x 3))*a*k +
    (inner ℝ (x 0) (x 4))*a*l +
    (inner ℝ (x 0) (x 5))*a*m +
    (inner ℝ (x 0) (x 6))*a*n +
    (inner ℝ (x 1) (x 2))*b*c +
    (inner ℝ (x 1) (x 3))*b*k +
    (inner ℝ (x 1) (x 4))*b*l +
    (inner ℝ (x 1) (x 5))*b*m +
    (inner ℝ (x 1) (x 6))*b*n +
    (inner ℝ (x 2) (x 3))*c*k +
    (inner ℝ (x 2) (x 4))*c*l +
    (inner ℝ (x 2) (x 5))*c*m +
    (inner ℝ (x 2) (x 6))*c*n +
    (inner ℝ (x 3) (x 4))*k*l +
    (inner ℝ (x 3) (x 5))*k*m +
    (inner ℝ (x 3) (x 6))*k*n +
    (inner ℝ (x 4) (x 5))*l*m +
    (inner ℝ (x 4) (x 6))*l*n +
    (inner ℝ (x 5) (x 6))*m*n)

variable {x : Fin 7 → V3}

set_option maxHeartbeats 1500000 in
theorem combination_sq (x : Fin 7 → V3) (a b c k l m n : ℝ) :
    ‖a • x 0 + b • x 1 + c • x 2 + k • x 3 + l • x 4 + m • x 5 + n • x 6‖^2 =
      quad x a b c k l m n := by
  simp only [norm_add_sq_real,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,quad]
  ring

def sg (d : ℤˣ) : ℝ := ((d : ℤ) : ℝ)

def atWord (x : Fin 7 → V3) (s : Fin 7 → ℤˣ) :=
  quad x (sg (s 0)) (sg (s 1)) (sg (s 2)) (sg (s 3)) (sg (s 4)) (sg (s 5)) (sg (s 6))

theorem eval_word (x : Fin 7 → V3) (s : Fin 7 → ℤˣ) :
    atWord x s = ‖∑ i, s i • x i‖^2 := by
  rw [atWord,← combination_sq]
  have hh (i : Fin 7) : sg (s i) • x i = s i • x i := by
    rcases Int.units_eq_one_or (s i) with h|h <;> simp [h,sg]
  simp [hh,Fin.sum_univ_succ,add_assoc]

theorem Input.hit (h : Opposite.Input x) {i : Fin 16} (hi : i ∉ missing) :
    atWord x (words i) = 1 := by
  rw [eval_word]
  exact (h.pattern i).mpr hi

theorem Input.miss (h : Opposite.Input x) {i : Fin 16} (hi : i ∈ missing) :
    atWord x (words i) < 1 := by
  rw [eval_word]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp h.cap (words i)) 2
  rw [one_pow] at hb
  exact lt_of_le_of_ne hb (fun he => (h.pattern i).mp he hi)

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
