import QubitMeasurements.Seven.RectangleCharge

/-! The deletion test uses the exact closed cutoff 1.0386 and retains the extra charge from both paths. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def pairSum (x : Fin 7 → V3) := ‖x 0‖ + ‖x 1‖
def gap (x : Fin 7 → V3) := ‖x 0 - x 1‖
def rest (x : Fin 7 → V3) := ‖x 2‖ + ‖x 3‖ + ‖x 4‖ + ‖x 5‖ + ‖x 6‖

theorem cost5 (a b c d e : ℝ) :
    (a+b+c+d+e)^2/5 ≤ a^2+b^2+c^2+d^2+e^2 := by
  linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (c-d),sq_nonneg (c-e),
    sq_nonneg (d-e)]

theorem weighted_six (r g t : ℝ) :
    15*((1+r)*g+t)^2 ≤ (18+6*r+13*r^2)*(g^2+t^2/5+2/3*(g+t)^2) := by
  linarith only [sq_nonneg (10*g*r-15*g+13*r*t+3*t)]

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.cost (h : Input x w) :
    gap x^2+(rest x)^2/5+2/3*(gap x+rest x)^2+2*pathCharge w ≤ 3 := by
  have hc := h.compensation
  simp [Twin.allowance,normSum,merge,Fin.sum_univ_succ] at hc
  unfold gap rest
  linarith only [hc,cost5 ‖x 2‖ ‖x 3‖ ‖x 4‖ ‖x 5‖ ‖x 6‖]

theorem Input.deletion (h : Input x w) {r : ℝ} (hr : 0 ≤ r)
    (hf : pairSum x ≤ (1+r)*gap x) :
    15*(normSum x)^2 ≤ (18+6*r+13*r^2)*(3-2*pathCharge w) := by
  have ht : normSum x = pairSum x + rest x := by
    simp [normSum,pairSum,rest,Fin.sum_univ_succ,add_assoc]
  have hn : 0 ≤ normSum x := by unfold normSum; positivity
  have hs := pow_le_pow_left₀ hn (ht.trans_le (add_le_add hf (le_refl (rest x)))) 2
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 15)).trans
    ((weighted_six r (gap x) (rest x)).trans
      (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr h.cost) (by positivity)))

theorem Input.low_loss (h : Input x w) (hf : pairSum x ≤ 5193/5000*gap x) :
    normSum x < benchmark := by
  have hb := h.deletion (r:=193/5000) (by norm_num) (by linarith only [hf])
  by_contra! hn
  have hd := pow_le_pow_left₀ (show (0:ℝ) ≤ benchmark by unfold benchmark; positivity) hn 2
  unfold benchmark at hd
  linarith only [hb,hd,h.path_pos,Omissions.root_bounds.1,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
