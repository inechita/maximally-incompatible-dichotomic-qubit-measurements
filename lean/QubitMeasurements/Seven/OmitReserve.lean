import QubitMeasurements.Seven.OmitPairErrors

/-! Distribute the linear score margin over the omitted deficits. Keep axis variance in the bound for every coefficient. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def widths (a b c : ℝ) := (a-mid)^2+(b-mid)^2+(c-mid)^2
def reserve (a b c : ℝ) := 84/100-20/9*a+130/3*widths a b c
def squares (a b c : ℝ) :=
  (a-218/1000)^2+(b-1925/10000)^2+(c-1925/10000)^2

theorem shift_square (x p y : ℝ) :
    43*(x-p)^2 ≤ 130/3*(x-y)^2 + 5590*(y-p)^2 := by
  linarith only [sq_nonneg (x-130*y+129*p)]

theorem reserve_floor (a b c : ℝ) : 383/1000 + 43*squares a b c ≤ reserve a b c := by
  have ha : (mid+1/39-218/1000)^2 ≤ (11/100000)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith only [mid_range.1,mid_range.2]) 2
  have hb : (mid-1925/10000)^2 ≤ (6/100000)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith only [mid_range.1,mid_range.2]) 2
  unfold reserve widths squares
  linarith only [shift_square a (218/1000) (mid+1/39),
    shift_square b (1925/10000) mid,shift_square c (1925/10000) mid,ha,hb,mid_range.2]

theorem reserve_min (a b c : ℝ) : 383/1000 ≤ reserve a b c :=
  le_trans (le_add_of_nonneg_right (by unfold squares; positivity)) (reserve_floor a b c)

theorem reserve_diag {a b c : ℝ} (h : 1 ≤ 47*(b*c)) :
    766/100*(b*c) - 1149/10000 + 645/100*squares a b c ≤
      1000/3*reserve a b c*(b*c)^2 := by
  have ht : 15/100 ≤ 1000/3*(b*c)^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) h 2]
  have hp : 0 ≤ squares a b c := by unfold squares; positivity
  linarith only [mul_le_mul_of_nonneg_right (reserve_floor a b c) (sq_nonneg (b*c)),
    mul_le_mul_of_nonneg_right ht hp,sq_nonneg (b*c-3/100)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
