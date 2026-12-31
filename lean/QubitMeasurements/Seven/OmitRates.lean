import QubitMeasurements.Seven.SingleLedger

/-! Rational majorants for a cyclic lower bound on the signed roots. The radius r bounds squared axis lengths from below. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Rates (r k p v a b : ℝ) : Prop where
  scale : 1/30 ≤ r-k
  radius : 0 < r - 30*k^2
  body : 0 < 1 - 153/1000 + r - 2*k - 60*k^2
  price : 0 < b
  first : 0 ≤ v
  second : 0 ≤ a
  low : b^2 ≤ (r-30*k^2)*(1-153/1000+r-2*k-60*k^2)
  dv : 153/1000-2*r ≤ 2*v*b
  da : 1-2*r ≤ 2*a*b
  base : p^2 < r*(1-2*r)
  slope : 153/1000-3*r ≤ 1-2*r-2*p
  cross : (153/1000-3*r)/16 ≤ p/2-r
  pay : 30 ≤ 60*(a+v)
  margin : (1+2*v)*k + 60*(a+v)*k^2 < 3*p-3*r/2-1/2

theorem first_rates : Rates (1/25) (6/1000) (1916/10000) (1/5) (251/100) (184/1000) := by
  constructor <;> norm_num

theorem second_rates : Rates (121/2500) (15/1000) (209/1000) (15/100) (241/100) (188/1000) := by
  constructor <;> norm_num

variable {r k p v a b : ℝ}

theorem Rates.affine (h : Rates r k p v a b) {u t : ℝ}
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hs : u+t ≤ 153/1000-3*r) :
    (p+u-t/4)^2 < (r+u)*(1-2*r-t) := by
  linarith only [h.base,mul_le_mul_of_nonneg_right (hs.trans h.slope) hu,
    mul_le_mul_of_nonneg_right (show t/16 ≤ p/2-r by linarith only [hu,hs,h.cross]) ht,
    mul_nonneg hu ht]

theorem recover {P T E X Y : ℝ} (h : X*(Y-E) ≤ P^2) (hl : b ≤ P)
    (hT : 0 ≤ T) (hE : 0 ≤ E) (hx : X ≤ 2*T*b) :
    X*Y ≤ (P+T*E)^2 := by
  linarith only [h,mul_le_mul_of_nonneg_right hx hE,
    mul_le_mul_of_nonneg_left hl (mul_nonneg hT hE),sq_nonneg (T*E)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
