import QubitMeasurements.Seven.OmitWalsh

/-! Keep both length variances when converting the score to a necessary cost inequality. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def variance (x : Fin 7 → V3) :=
  (‖x 0‖-Real.sqrt 3/9)^2+(‖x 1‖-Real.sqrt 3/9)^2+(‖x 2‖-Real.sqrt 3/9)^2

def slope (t : ℝ) := if 0 ≤ t then (53:ℝ)/100 else 1/2
def fee (t : ℝ) := 8*Real.sqrt 3/15-slope t*t

theorem sqrt_upper : Real.sqrt 3 ≤ 17321/10000 := by
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]

theorem fee_bound {t : ℝ} (hl : -(4/100) ≤ t) (hu : t ≤ 28/1000) :
    9/10 ≤ fee t ∧ fee t ^ 2 ≤ 24/25*(1-(t+1/9)) := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold fee slope
  split
  next ht =>
    constructor
    · linarith only [root_bounds.1,hu]
    · linarith only [hh,ht,mul_le_mul_of_nonneg_right hu ht,
        mul_le_mul_of_nonneg_right root_bounds.1 ht]
  next ht =>
    have hn := le_of_not_ge ht
    constructor
    · linarith only [root_bounds.1,hn]
    · linarith only [hh,hn,mul_le_mul_of_nonpos_right hl hn,
        mul_le_mul_of_nonpos_right sqrt_upper hn]

variable {x : Fin 7 → V3}

theorem variance_pos (x : Fin 7 → V3) : 0 ≤ variance x := by unfold variance; positivity
theorem spread_pos (x : Fin 7 → V3) : 0 ≤ spread x := by unfold spread; positivity

theorem variance_eq (x : Fin 7 → V3) :
    lengths x = Real.sqrt 3/3 + 3*Real.sqrt 3/2*(shift x-variance x) := by
  have he : variance x = shift x + 2/9 - 2*Real.sqrt 3/9*lengths x := by
    unfold variance lengths shift S
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [he]
  linarith only [congrArg (fun y : ℝ => y*lengths x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

theorem Zone.loss (h : Zone x) :
    Real.sqrt 3/3 + 3/4*(shift x + excess x) + 3/2*spread x ≤ lengths x := by
  have hl := h.score
  simp [benchmark,normSum,Fin.sum_univ_succ] at hl
  have hh := body_square h.input
  unfold Tb at hh
  unfold spread shift lengths excess
  linarith only [hl,hh,mass h.input]

theorem fee_identity (x : Fin 7 → V3) :
    2*fee (shift x)*lengths x =
      16/15+24/5*(shift x-variance x)-2*slope (shift x)*shift x*lengths x := by
  have hh := congrArg (fun s : ℝ => Real.sqrt 3*s) (variance_eq x)
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold fee
  linarith only [hh,hr,congrArg (fun y : ℝ => y*(shift x-variance x)) hr]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
