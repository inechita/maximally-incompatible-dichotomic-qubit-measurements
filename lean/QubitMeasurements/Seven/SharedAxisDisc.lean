import QubitMeasurements.Seven.SharedAxisBudget

/-! Two exact Bernstein certificates after eliminating the merged cost. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


def intercept (l : ℝ) :=
  (2*l+3)*(568/1000-1+l-l^2 + l*(568/1000-l^2-3*(191/100-l)^2/13))
def slope (l : ℝ) := (2*l+3)*(3*l^2+2*l^3)-2*l^2
def curvature (l : ℝ) := (2*l+3)*(4*l^2+2*l^3)-2*l

/- Closed intervals meet at 18/25. Certifying a margin avoids any
need for a strict test on the endpoint powers. -/
set_option maxHeartbeats 3000000 in
theorem discriminant {l : ℝ} (hl : 1/2 ≤ l) (hu : l ≤ 1) :
    0 < -4*intercept l*curvature l-slope l^2 := by
  rcases le_total l (18/25) with h|h
  · have ha : 0 ≤ 100*l-50 := by linarith
    have hb : 0 ≤ 72-100*l := by linarith
    have e : 3483331816250000000000000*(-4*intercept l*curvature l-slope l^2-1/100) =
        247136718750000*(72-100*l)^8 +
        1881090820312500*(100*l-50)^1*(72-100*l)^7 +
        5975302902734375*(100*l-50)^2*(72-100*l)^6 +
        10198081259718750*(100*l-50)^3*(72-100*l)^5 +
        9992112486143125*(100*l-50)^4*(72-100*l)^4 +
        5527684177664200*(100*l-50)^5*(72-100*l)^3 +
        1569409786466908*(100*l-50)^6*(72-100*l)^2 +
        195400009489184*(100*l-50)^7*(72-100*l)^1 +
        18302518727704*(100*l-50)^8 := by
      unfold intercept slope curvature
      ring
    have z : 0 ≤ 3483331816250000000000000*(-4*intercept l*curvature l-slope l^2-1/100) := by
      rw [e]
      positivity
    linarith only [z]
  · have ha : 0 ≤ 100*l-72 := by linarith
    have hb : 0 ≤ 100-100*l := by linarith
    have e : 2997696520000000000000000*(-4*intercept l*curvature l-slope l^2-1/100) =
        2287814840963*(100-100*l)^8 +
        10510268326048*(100*l-72)^1*(100-100*l)^7 +
        154099558506026*(100*l-72)^2*(100-100*l)^6 +
        1040818414887300*(100*l-72)^3*(100-100*l)^5 +
        3210846055348750*(100*l-72)^4*(100-100*l)^4 +
        5305694398375000*(100*l-72)^5*(100-100*l)^3 +
        4909131516406250*(100*l-72)^6*(100-100*l)^2 +
        2410056289062500*(100*l-72)^7*(100-100*l)^1 +
        490721435546875*(100*l-72)^8 := by
      unfold intercept slope curvature
      ring
    have z : 0 ≤ 2997696520000000000000000*(-4*intercept l*curvature l-slope l^2-1/100) := by
      rw [e]
      positivity
    linarith only [z]

theorem quadratic {l : ℝ} (hl : 1/2 ≤ l) (hu : l ≤ 1) (t : ℝ) :
    intercept l + slope l*t - curvature l*t^2 < 0 := by
  have hp : 0 < l := by linarith only [hl]
  have hD : 0 < curvature l := by
    unfold curvature
    linarith only [mul_le_mul_of_nonneg_left hl hp.le,hp,pow_pos hp 3,pow_pos hp 4]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*curvature l by positivity)
  linarith only [discriminant hl hu,sq_nonneg (2*curvature l*t-slope l)]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
