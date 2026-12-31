import QubitMeasurements.Seven.RectanglePayment

/-! The deletion comparison includes its endpoint. At the weighted inequality we retain equality in the residual. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Omissions

def surplus (x : Fin 7 → V3) (w : Fin 10 → ℝ) :=
  3*minimumCost w + total w *
    (65/100*variance (reorder x) + 34/100*‖common (reorder x)‖^2 -
      17/10*extra w - 14/10*w 2)

def Cleared (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop :=
  pairSum x ≤ 5193/5000*gap x ∨ 0 < surplus x w ∨
  ∃ r : ℝ, 0 ≤ r ∧ pairSum x ≤ (1+r)*gap x ∧
    (18+6*r+13*r^2)*(3-2*pathCharge w) < 15*benchmark^2

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.surplus_le (h : Input x w) (hs : benchmark ≤ normSum x) :
    surplus x w ≤ 0 := by
  have hc : Candidate (reorder x) w :=
    ⟨h.chart,by rwa [reorder_sum],h.pos,h.positive.2.2.2.2.2⟩
  obtain ⟨y,hy,he⟩ := hc.limit
  unfold surplus
  linarith only [mul_le_mul_of_nonneg_left he (total_nonneg h.pos),lower h.pos hy]

theorem Input.cleared (h : Input x w) (hc : Cleared x w) : normSum x < benchmark := by
  rcases hc with hl | hu | ⟨r,hr,hf,he⟩
  · exact h.low_loss hl
  · exact lt_of_not_ge fun hs => hu.not_ge (h.surplus_le hs)
  · by_contra! hn
    have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ benchmark by unfold benchmark; positivity) hn 2
    linarith only [hh,h.deletion hr hf,he]

theorem Input.obligations (h : Input x w) (hs : benchmark ≤ normSum x) :
    5193/5000*gap x < pairSum x ∧ surplus x w ≤ 0 ∧
    ∀ r : ℝ, 0 ≤ r → pairSum x ≤ (1+r)*gap x →
      15*benchmark^2 ≤ (18+6*r+13*r^2)*(3-2*pathCharge w) := by
  refine ⟨lt_of_not_ge fun hf => (h.low_loss hf).not_ge hs,h.surplus_le hs,?_⟩
  intro r hr hf
  exact le_of_not_gt fun he => (h.cleared (.inr (.inr ⟨r,hr,hf,he⟩))).not_ge hs

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
