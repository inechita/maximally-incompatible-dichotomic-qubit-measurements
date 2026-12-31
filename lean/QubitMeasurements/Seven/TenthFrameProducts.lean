import QubitMeasurements.Seven.TenthFrameHeight

/-! Exact projected entries in the ten native coordinates. The scale is positive at every real root of an actual expansion. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {r : Fin 7 → ℝ}

def armB (w : Fin 10 → ℝ) := w 3 + w 9
def armD (w : Fin 10 → ℝ) := w 5 + w 9
def axisP (w : Fin 10 → ℝ) := w 0 + w 9
def axisS (w : Fin 10 → ℝ) := w 1 + w 9
def separation (w : Fin 10 → ℝ) := w 2 - w 9
def lateral (w : Fin 10 → ℝ) := w 8 + w 9

def lower (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) :=
  armB w * axisS w * r 6 + armD w * axisP w * r 3
def tiltL (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) := armB w * w 4 * r 6
def tiltM (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) := armD w * w 7 * r 3
def centerProduct (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) :=
  separation w * (r 3 * r 6) - lower r w
def floor0 (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) :=
  r 0 * (r 3 * r 6) - (armB w)^2 * r 6 - (armD w)^2 * r 3
def floor1 (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) :=
  r 1 * (r 3 * r 6) - (axisS w)^2 * r 6 - (axisP w)^2 * r 3

structure Products (H : Fin 7 → Fin 7 → ℝ) (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) : Prop where
  axis3 : 0 < r 3
  axis6 : 0 < r 6
  h00 : H 0 0 = floor0 r w
  h11 : H 1 1 = floor1 r w
  h01 : H 0 1 = -centerProduct r w
  h02 : H 0 2 = centerProduct r w - tiltL r w - tiltM r w
  h12 : H 1 2 = (axisS w + (w 0 + w 2)) * (r 3 * r 6) +
    axisS w * (axisS w + w 4) * r 6 + axisP w * (axisP w + w 7) * r 3
  h04 : H 0 4 = (armD w + w 6) * (r 3 * r 6) + (armD w)^2 * r 3 - tiltL r w
  h05 : H 0 5 = tiltM r w - (armB w + w 6) * (r 3 * r 6) - (armB w)^2 * r 6
  col4 : H 1 4 + H 2 4 = tiltM r w - (lateral w + w 4) * (r 3 * r 6) - (w 4)^2 * r 6
  col5 : H 1 5 + H 2 5 = (lateral w + w 7) * (r 3 * r 6) + (w 7)^2 * r 3 - tiltL r w
  h45 : H 4 5 = (w 6 + lateral w) * (r 3 * r 6) - tiltL r w - tiltM r w

set_option maxHeartbeats 2000000 in
theorem Expansion.products (h : Expansion x w) (hr : Root w r) :
    Products (heightGram x) r w := by
  rw [h.root_iff.mp hr]
  have e := h.entries
  refine ⟨h.axis_positive.1,h.axis_positive.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [heightGram,real_inner_self_eq_norm_sq,real_inner_comm (x 3) (x 4),
      real_inner_comm (x 3) (x 5),e.g01,e.g02,e.g03,e.g04,e.g05,e.g06,e.g12,
      e.g13,e.g14,e.g15,e.g16,e.g23,e.g24,e.g25,e.g26,e.g34,e.g35,e.g45,e.g46,e.g56,
      floor0,floor1,centerProduct,lower,tiltL,tiltM,armB,armD,axisS,axisP,lateral,separation]
    ring

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
