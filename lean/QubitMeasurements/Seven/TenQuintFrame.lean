import QubitMeasurements.Seven.TenQuintPay
import QubitMeasurements.Seven.TenWSupportAxis

/-! Direct support inequality on the native positive-contact region.
The omitted direction is restored by the positive scale R and the q⁵ factor.
No choice of a distinguished shortest or longest column is needed. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
open Displacement.Double.Tail.Polar Displacement.Double.Tail.Polar.Support
  Displacement.Double.Tail.Polar.Support.Axis
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def height (f : Frame) (p t q y : ℝ) :=
  5*y*(q*(f.a+2*f.b*t)+2*(f.a+f.b*p)+
    f.R*y*(2*(1+p^2)-q*(1-p*t)+2*q^2*(1+t^2)))/4

def tiltPrice (f : Frame) (p t q y : ℝ) :=
  (9*f.R+7*height f p t q y)/20

def totalM (f : Frame) (p t q y : ℝ) :=
  let F := f.a+f.b*p+y*f.R*(1+p^2)
  (f.a+f.b*t)*F+q*(y*(1+t^2)*f.R*F-(f.a+y*f.R*(1-p*t))^2)

def totalN (f : Frame) (p t q y : ℝ) :=
  f.R*((f.a+f.b*t)*(1+p^2)+
    q*((1+t^2)*(f.a+f.b*p)+2*y*f.R*(t+p)^2-2*f.a*(1-p*t)))

def divisor (p t q y : ℝ) := (4*y*q*(t+p)+2*(p+q*t))*(t+p)
def axisWeight (p t q y : ℝ) := (4*p+2*t)*divisor p t q y

def rebate (f : Frame) (p t q y : ℝ) :=
  let Z := f.b^2*(t+p)^2-4*f.a*f.b*p*t*(t+p)-4*f.b^2*p^2*t^2
  4*p*q*y*Z+t*divisor p t q y*(2*f.b*f.R*(t-p)*y-f.R^2*y^2*(t+p)^2)

def balance (f : Frame) (y H K m n w v : ℝ) :=
  let cost := (293*f.R^2/125-29*(f.a-f.b)^2/99)*f.R*v-3*(f.R-f.a)*w/2
  365*K*(f.R+H)*m*f.R^3*v/100-(f.R+K)*(K*cost*m+H*f.R^3*v*(m+y*n))

def value (f : Frame) (p t q y : ℝ) :=
  balance f y (height f p t q y) (tiltPrice f p t q y) (totalM f p t q y)
    (totalN f p t q y) (rebate f p t q y) (axisWeight p t q y)

variable {f : Frame} {p t q y x : ℝ}

theorem scale_H (hp : f.p = f.R*p) (hq : f.q = f.R*q) :
    y*floorVal f t y f.q = f.R*height f p t q y := by
  unfold floorVal height stem brace fixed
  rw [hp,hq]
  ring

theorem scale_M (hp : f.p = f.R*p) (hq : f.q = f.R*q) :
    Support.Axis.mass f t y f.q = f.R*totalM f p t q y := by
  unfold Support.Axis.mass fixed stem totalM
  rw [hp,hq]
  ring

theorem scale_N (hp : f.p = f.R*p) (hq : f.q = f.R*q) :
    slope f t y f.q = f.R*totalN f p t q y := by
  unfold slope bar totalN
  rw [hp,hq]
  ring

theorem scale_W (hp : f.p = f.R*p) (hq : f.q = f.R*q) :
    4*f.p*f.q*(y*radial f t)+f.R*t*denom f t y f.q*clipped f t y =
      f.R^4*rebate f p t q y := by
  unfold radial denom clipped rebate divisor
  simp only [bar,hp,hq]
  ring

theorem scale_V (hp : f.p = f.R*p) (hq : f.q = f.R*q) :
    (4*f.p+2*f.R*t)*denom f t y f.q = f.R^4*axisWeight p t q y := by
  unfold denom bar axisWeight divisor
  rw [hp,hq]
  ring

theorem scale_bill (y H H₀ K m n w v : ℝ) (hc : f.R^2 = f.a^2+f.b^2)
    (hh : y*H₀=f.R*H) :
    charge f y (20*f.R*K) H₀ (f.R*m) (f.R*n) (f.R^4*w) (f.R^4*v) =
      400*f.R^7*(f.R+f.a)*balance f y H K m n w v := by
  unfold charge balance d J
  rw [mul_assoc (20*f.R^2) y H₀,hh,show f.b^2 = (f.R+f.a)*(f.R-f.a) by linarith only [hc]]
  ring

theorem scale (hp : f.p = f.R*p) (hq : f.q = f.R*q) (hc : f.R^2 = f.a^2+f.b^2) :
    evaluate f t y f.q = 400*f.R^7*(f.R+f.a)*value f p t q y := by
  have hh := scale_H (t:=t) (y:=y) hp hq
  have hk : tiltVal f t y f.q = 20*f.R*tiltPrice f p t q y := by
    unfold tiltVal tiltPrice
    linarith only [hh]
  unfold evaluate value
  rw [hk,scale_M hp hq,scale_N hp hq,scale_W hp hq,scale_V hp hq]
  exact scale_bill _ _ _ _ _ _ _ _ hc hh

end
end QubitSettings.Seven.Census.Deletion.Ten.Quint
