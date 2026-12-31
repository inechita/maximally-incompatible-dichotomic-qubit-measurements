import QubitMeasurements.Seven.SharedAxisSchur

/-! Eliminate the common pole and axis projection cost in native coordinates. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


variable {w : Fin 10 → ℝ}

def sideTrace (x : Fin 7 → V3) : ℝ := ‖x 4‖^2 + ‖x 5‖^2
def tailTrace (x : Fin 7 → V3) : ℝ := ‖x 2‖^2 + ‖x 3‖^2 + sideTrace x + ‖x 6‖^2
def excess (w : Fin 10 → ℝ) : ℝ := w 0 + w 8 + 2*w 9

theorem Expansion.radius_balance (h : Expansion x w) :
    ‖chord x‖^2 + ‖D x‖^2 + 2*(left x + right x) + ‖x 6‖^2 + 2*excess w =
      1 - sideTrace x := by
  have hu : ‖N x - x 0 - x 0‖^2 = ‖N x‖^2 := by
    rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,h.toInput.geometry.1,
      real_inner_self_eq_norm_sq]
    ring
  rw [show N x - x 0 - x 0 = chord x + (x 4 + x 5) + x 6 by unfold N chord; abel,
    norm_add_sq_real,norm_add_sq_real,norm_add_sq_real,inner_add_left,inner_add_left,
    h.toInput.rectangle.2.1,h.entries.g45,h.entries.g46,h.entries.g56,inner_add_right,
    ← left,← right] at hu
  unfold excess sideTrace
  linarith only [hu,h.toInput.pole_sum]

theorem Expansion.balance (h : Expansion x w) :
    1 = tailTrace x + (left x + right x) + reach x + 2*excess w := by
  have hr := h.radius_balance
  rw [D,norm_add_sq_real,h.entries.g23] at hr
  rw [tailTrace,h.entries.reach_eq,← h.entries.cross.1,← h.entries.cross.2,spineMass]
  linarith only [hr]

theorem Expansion.projections (h : Expansion x w) (hs : Screen x w) :
    ∃ Q : ℝ, Q*‖x 6‖^2 = mass x w ^ 2 ∧
      reach x ^ 2 ≤ ‖chord x‖^2*(1-sideTrace x-Q) ∧
      Q*‖x 0‖^2*‖chord x‖^2 < ‖x 0‖^2*‖chord x‖^2-depth x ^ 2 := by
  have hh := h.toInput.last_pos
  have hm : 0 < ‖chord x‖^2 := by
    rw [chord,norm_sub_sq_real,real_inner_comm]
    linarith only [h.toInput.obtuse,sq_nonneg ‖x 0‖,sq_nonneg ‖x 1‖]
  have ha := projection_sq hh h.toInput.rectangle.2.1 (x 0)
  have hd : inner ℝ (chord x) (x 0) = -depth x := by
    rw [chord,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm,depth]
    ring
  rw [hd,neg_sq,real_inner_comm (x 0) (x 6),h.entries.g06] at ha
  let Q := mass x w ^ 2 / ‖x 6‖^2
  have he : Q * ‖x 6‖^2 = mass x w ^ 2 := div_mul_cancel₀ _ hh.ne'
  refine ⟨Q,he,schur_cost hh hm h.mass_pos h.toInput.depth_pos (sub_pos.mpr hs.component)
    (by unfold sideTrace; positivity) he ha ?_ hs.projected⟩
  have hb := hs.bessel
  unfold radial at hb
  rw [← h.radius_balance,show mass x w = ‖x 6‖^2 + excess w by unfold mass excess; ring]
  unfold excess
  linarith only [hb]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
