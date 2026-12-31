import QubitMeasurements.Seven.RectangleCells

/-! The last coordinate at stationarity. Keep the unscaled polynomial until H is known to be positive. The normalized polynomial is monic, including when a lower coefficient vanishes. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

structure Quartic where
  H : ℝ
  k : ℝ
  G : ℝ

def State.quartic (s : State) : Quartic := ⟨s.H,s.w 0,s.G⟩
def State.pivot (s : State) := s.a*s.b + s.b^2 + s.w 0

variable (q : Quartic) (p : ℝ)

def Quartic.beta := 1-q.H
def Quartic.c := q.beta*q.k^2/q.H
def Quartic.X := p-q.k
def Quartic.A := p^2+q.c
def Quartic.B := p^2-2*q.k*p-q.c
def Quartic.T := q.beta*q.X p-q.A p
def Quartic.D := 2*p*q.B p-q.X p*q.A p
def Quartic.P := (q.A p)^2+q.beta*q.G*q.B p-2*p*q.beta*(q.X p)^2

def Quartic.raw :=
  (q.H*p^2+q.beta*q.k^2)^2 +
    q.H*q.beta*q.G*(q.H*(p^2-2*q.k*p)-q.beta*q.k^2) -
    2*p*q.beta*q.H^2*(q.X p)^2

theorem Quartic.raw_zero (h : q.H = 0) : q.raw p = q.k^4 := by
  unfold Quartic.raw Quartic.beta
  rw [h]
  ring

theorem Quartic.raw_zero_iff (h : q.H = 0) : q.raw p = 0 ↔ q.k = 0 := by
  rw [q.raw_zero p h]
  simp

theorem Quartic.scale (h : q.H ≠ 0) : q.raw p = q.H^2*q.P p := by
  unfold Quartic.raw Quartic.P Quartic.A Quartic.B Quartic.c
  field_simp

theorem Quartic.raw_iff (h : q.H ≠ 0) : q.raw p = 0 ↔ q.P p = 0 := by
  rw [q.scale p h,mul_eq_zero]
  simp [h]

def Quartic.lin := -2*q.beta*q.k*(q.G+q.k)
def Quartic.quad := 2*q.c+q.beta*q.G+4*q.beta*q.k
def Quartic.constTerm := q.c*(q.c-q.beta*q.G)

theorem Quartic.monic : q.P p =
    p^4-2*q.beta*p^3+q.quad*p^2+q.lin*p+q.constTerm := by
  unfold Quartic.P Quartic.A Quartic.B Quartic.X Quartic.quad Quartic.lin Quartic.constTerm
  ring

/-- The first two formal derivatives, expressed without division. -/
def Quartic.dP := 4*p*q.A p+2*q.beta*q.G*q.X p-2*q.beta*(q.X p)^2-4*q.beta*p*q.X p
def Quartic.ddP := 4*q.A p+8*p^2+2*q.beta*q.G-8*q.beta*q.X p-4*q.beta*p

theorem Quartic.dP_eq : q.dP p = 4*p^3-6*q.beta*p^2+2*q.quad*p+q.lin := by
  unfold Quartic.dP Quartic.A Quartic.X Quartic.quad Quartic.lin
  ring

theorem Quartic.ddP_eq : q.ddP p = 12*p^2-12*q.beta*p+2*q.quad := by
  unfold Quartic.ddP Quartic.A Quartic.X Quartic.quad
  ring

theorem Quartic.firstIdentity :
    q.B p*q.dP p - 2*q.X p*q.P p = -2*q.D p*q.T p := by
  unfold Quartic.P Quartic.dP Quartic.D Quartic.T Quartic.A Quartic.B Quartic.X
  ring

theorem Quartic.secondIdentity :
    q.B p*q.ddP p - 2*q.P p = -6*q.B p*q.T p-2*q.D p*(q.beta-2*p) := by
  unfold Quartic.P Quartic.ddP Quartic.D Quartic.T Quartic.A Quartic.B Quartic.X
  ring

structure Admissible (q : Quartic) (p : ℝ) : Prop where
  hinge : 0 < q.H
  beta : 0 < q.beta
  k : 0 < q.k
  x : 0 < q.X p
  den : 0 < q.B p
  order : p*q.A p < q.beta*q.B p
  root : q.P p = 0

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
