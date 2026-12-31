import QubitMeasurements.Seven.TenWCoordinates

/-! Factor the axial products and the two weighted polynomials.
At fixed frame the three products reduce to affine functions of y.
The common factor in the original univariate sign test will be positive. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 2600000
noncomputable section

def A (f : Frame) (y : ℝ) :=
  f.a*f.q + y*((f.q+f.r)*f.q-f.p*f.s)
def B (f : Frame) (y : ℝ) :=
  f.b*f.s + y*((f.p+f.s)*f.s-f.q*f.r)
def C (f : Frame) (y : ℝ) :=
  f.a*f.r+f.b*f.p+y*((f.q+f.r)*f.r+(f.p+f.s)*f.p)

def D (f : Frame) (y : ℝ) := A f y * B f y * C f y
def M (f : Frame) (y : ℝ) :=
  A f y * B f y + (A f y + B f y)*C f y
def N (f : Frame) (y : ℝ) :=
  ((f.q+f.r)^2+f.p^2)*B f y + (f.q^2+f.s^2)*C f y +
    (f.r^2+(f.p+f.s)^2)*A f y

def L (f : Frame) := base f.p f.q f.r f.s
def U (f : Frame) := signed f.b f.p f.q f.r f.s
def Z (f : Frame) := radialTop f.a f.b f.p f.q f.r f.s
def V (f : Frame) (y : ℝ) := (4*y*L f+2*f.R*(f.p+f.s))*L f

variable (f : Frame) (K y : ℝ)

theorem factor_A :
    tu (K*f.a) (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s) = K^2*y*A f y := by
  unfold tu A
  ring

theorem factor_B :
    uv (K*f.b) (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s) = K^2*y*B f y := by
  unfold uv B
  ring

theorem factor_C :
    tv (K*f.a) (K*f.b) (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s) = K^2*y*C f y := by
  unfold tv C
  ring

theorem factor_D :
    triple (K*f.a) (K*f.b) (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s) = K^6*y^3*D f y := by
  rw [triple,factor_A,factor_B,factor_C,D]
  ring

theorem factor_M :
    denominator (K*f.a) (K*f.b) (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s) = K^4*y^2*M f y := by
  rw [denominator,factor_A,factor_B,factor_C,M]
  ring

theorem factor_N :
    numerator (K*f.a) (K*f.b) (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s) = K^4*y^3*N f y := by
  rw [numerator,factor_A,factor_B,factor_C,N]
  ring

theorem factor_L :
    base (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s) = K^2*y^2*L f := by
  unfold L base
  ring

theorem factor_U :
    signed (K*f.b) (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s) = K^3*y^2*U f := by
  unfold U signed
  ring

theorem factor_Z :
    radialTop (K*f.a) (K*f.b) (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s) = K^6*y^4*Z f := by
  unfold Z radialTop base offset
  ring

theorem factor_V :
    radialBase (K*f.R) (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s) = K^4*y^3*V f y := by
  unfold V L radialBase base
  ring

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
