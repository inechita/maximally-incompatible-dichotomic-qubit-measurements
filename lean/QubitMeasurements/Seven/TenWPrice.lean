import QubitMeasurements.Seven.TenWRoot

/-! Eliminate all three axial components of the last columns from
their weighted Cauchy bound. The weights are recovered from dot
products, so the necessary cut is polynomial in signed planar data. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail

local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3000000
noncomputable section

def tu (a p q r s : ℝ) := (a+q+r)*q-p*s
def uv (b p q r s : ℝ) := (b+p+s)*s-q*r
def tv (a b p q r s : ℝ) := (a+q+r)*r+(b+p+s)*p

def denominator (a b p q r s : ℝ) :=
  tu a p q r s * uv b p q r s + (tu a p q r s + uv b p q r s)*tv a b p q r s

def numerator (a b p q r s : ℝ) :=
  ((q+r)^2+p^2)*uv b p q r s + (q^2+s^2)*tv a b p q r s + (r^2+(p+s)^2)*tu a p q r s

def variance (t u v l m n : ℝ) :=
  v*(u*l-t*m)^2 + t*(v*m-u*n)^2 + u*(t*n-v*l)^2

variable {a b H p q r s t u v l j k : ℝ}

theorem Shape.products (h : Shape a b H p q r s t u v) :
    tu a p q r s = t*u ∧ uv b p q r s = u*v ∧ tv a b p q r s = t*v := by
  unfold tu uv tv
  exact ⟨by linarith only [h.first],by linarith only [h.second],h.third⟩

theorem Shape.den (h : Shape a b H p q r s t u v) :
    denominator a b p q r s = H*t*u*v := by
  obtain ⟨x,y,z⟩ := h.products
  rw [denominator,x,y,z,← h.total]
  ring

theorem Shape.den_pos (h : Shape a b H p q r s t u v) :
    0 < denominator a b p q r s := by
  rw [h.den]
  exact mul_pos (mul_pos (mul_pos h.hp h.tp) h.up) h.vp

theorem Shape.account (h : Shape a b H p q r s t u v)
    (hx : l^2 = (q+r)^2+p^2+t^2)
    (hy : j^2 = q^2+s^2+u^2)
    (hz : k^2 = r^2+(p+s)^2+v^2) :
    denominator a b p q r s * (l+j+k)^2 + H*variance t u v l j k =
      H^2 * (denominator a b p q r s + numerator a b p q r s) := by
  obtain ⟨x,y,z⟩ := h.products
  rw [h.den,numerator,x,y,z,variance,← h.total]
  linear_combination ((t+u+v)^2*u*v)*hx + ((t+u+v)^2*t*v)*hy + ((t+u+v)^2*t*u)*hz

theorem Shape.weighted (h : Shape a b H p q r s t u v)
    (hx : l^2 = (q+r)^2+p^2+t^2)
    (hy : j^2 = q^2+s^2+u^2)
    (hz : k^2 = r^2+(p+s)^2+v^2) :
    denominator a b p q r s * (l+j+k)^2 ≤
      H^2 * (denominator a b p q r s + numerator a b p q r s) := by
  rw [← h.account hx hy hz]
  apply le_add_of_nonneg_right
  exact mul_nonneg h.hp.le (add_nonneg (add_nonneg (mul_nonneg h.vp.le (sq_nonneg _))
    (mul_nonneg h.tp.le (sq_nonneg _))) (mul_nonneg h.up.le (sq_nonneg _)))

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
