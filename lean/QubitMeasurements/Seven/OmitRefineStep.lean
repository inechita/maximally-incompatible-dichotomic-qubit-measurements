import QubitMeasurements.Seven.OmitStep

/-! Soundness of one tightening step or terminal strict comparison. No candidate bound enters the argument without its inequalities. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def cutoff : ℝ := 7/10000

variable {x : Fin 7 → V3} {R M : ℝ}

theorem Window.refine (w : Window x R M) (h : Zone x) (hd : D x ≤ cutoff)
    (G v s R' M' : ℝ) (hg : 0 ≤ G)
    (hc : (242+2*R^2)*cutoff ≤ (1-R*cutoff)*G)
    (hp : 0 ≤ 10/9*M*(2+G)+17*cutoff-84/100)
    (hu : (10/9*M*(2+G)+17*cutoff-84/100)*cutoff ≤ 13/100*v)
    (hw : Step v s R' M') : Window x R' M' := by
  apply hw.window h
  linarith only [h.improve w hd hg hc,spread_pos x,
    mul_le_mul_of_nonneg_left hd hp,hu]

theorem Window.stop (w : Window x R M) (h : Zone x) (hd : D x ≤ cutoff)
    (G : ℝ) (hg : 0 ≤ G)
    (hc : (242+2*R^2)*cutoff ≤ (1-R*cutoff)*G)
    (hp : 10/9*M*(2+G)+17*cutoff-84/100 < 0) : False := by
  linarith only [h.improve w hd hg hc,spread_pos x,variance_pos x,
    mul_neg_of_neg_of_pos hp (paid_pos h.input)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
