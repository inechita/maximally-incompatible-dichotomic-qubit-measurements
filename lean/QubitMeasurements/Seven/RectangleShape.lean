import QubitMeasurements.Seven.RectanglePair

/-! A scalar chart for the remaining optimization. Weak records the equations before using the transverse rank identities. No feasibility converse is presumed. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

structure State where
  a : ℝ
  b : ℝ
  q : ℝ
  E : ℝ
  C : ℝ
  U : ℝ
  V : ℝ
  G : ℝ
  l : ℝ
  m : ℝ
  w : Fin 10 → ℝ

def projectState (x : Fin 7 → V3) (w : Fin 10 → ℝ) (l m : ℝ) : State :=
  ⟨‖x 0‖,‖x 1‖,baseSq x,‖x 3‖^2,‖x 4‖^2,‖x 5‖^2,‖x 6‖^2,gap x^2,l,m,w⟩

variable (s : State)
def State.H := s.q+s.E+2*slope s.w
def State.M := s.U+s.V+2*s.w 3
def State.J := 1-s.q-s.M
def State.f := s.a+s.b
def State.W := s.C + splitMass s.w
def State.I := s.G + slope s.w + shift s.w
def State.remaining := Real.sqrt s.q + Real.sqrt s.E + Real.sqrt s.C +
  Real.sqrt s.U + Real.sqrt s.V
def State.score := s.f + s.remaining
def State.allow := 3-(s.G+s.q+s.E+s.C+s.U+s.V)-
  2/3*(Real.sqrt s.G+s.remaining)^2
def State.path := s.w 6 * s.q / (splitMass s.w * s.w 3)
def State.offset := s.J*alpha s.w/s.W
def State.rate := s.J*splitMass s.w/(s.M*s.W)
def State.eval := curve s.q s.M s.J s.offset s.rate s.path

structure Weak : Prop where
  pos : ∀ i, 0 ≤ s.w i
  strict : 0 < s.w 0 ∧ 0 < s.w 3 ∧ 0 < s.w 4 ∧ 0 < s.w 5 ∧
    0 < s.w 6 ∧ 0 < s.w 7 ∧ 0 < alpha s.w
  lengths : 0 < s.b ∧ s.b < s.a ∧ 0 < s.q ∧ 0 ≤ s.E ∧ 0 ≤ s.C ∧
    0 ≤ s.U ∧ 0 ≤ s.V ∧ 0 ≤ s.G
  order : 0 < s.m ∧ s.m ≤ s.l ∧ s.l < s.b ∧ s.w 7 < s.w 5
  singleton : splitMass s.w * s.w 3 * slope s.w = s.w 6*s.q*shift s.w
  other : splitMass s.w * (s.q*(s.w 2-s.w 8)+s.w 3*s.w 5) =
    s.q*alpha s.w*(s.w 2-s.w 8+s.w 4)
  left : s.w 6*s.q*(s.U+s.w 3) = splitMass s.w * s.w 3*(s.q+s.w 3)
  right : alpha s.w*s.q*(s.V+s.w 3) = splitMass s.w * s.w 3*(s.q+s.w 3)
  normal : s.l*(1-s.H) = s.a*(s.b*s.f+s.w 0)
  slopeEq : s.m*s.H = s.a*s.w 0
  gapEq : s.G = s.f^2-2*s.a*s.l
  spreadEq : s.l*s.b*(s.a-s.b) = (s.l+s.m)*s.w 0
  first : s.a*(s.b-s.l) = overlap s.w
  direction : (s.b-s.l)*(s.w 5-s.w 7) =
    (s.a-s.b)*s.w 7 + s.m*(s.q+slope s.w)
  second : (s.f-2*s.l)*s.w 4 = s.l*s.V+(s.l+s.m)*(s.w 3+s.w 6)
  lengthEq : s.H*s.b^2*(s.a^2-s.b^2-2*s.w 0) = (s.w 0)^2

structure Budget : Prop where
  high : 12987/12500 * Real.sqrt s.G < s.f
  score : benchmark ≤ s.score
  full : s.a^2+s.b^2+s.q+s.E+s.C+s.U+s.V+2/3*s.score^2 ≤ 3
  charge : 2*pathCharge s.w ≤ s.allow

structure RankData : Prop where
  domain : 0 < s.M ∧ 0 < s.J ∧ alpha s.w < s.W ∧ s.W < s.J
  circle : s.J*(splitMass s.w^2+s.M*splitMass s.w) = s.M*s.W*(s.J-s.W)
  split : splitMass s.w^2*s.w 3*(s.q+s.w 3) = alpha s.w*s.w 6*s.q*s.M
  radial : s.M*s.W*s.I = s.M*s.J*alpha s.w + s.J*splitMass s.w*shift s.w
  swing : s.q*s.M*s.J*s.G =
    s.M*s.J*slope s.w^2 + s.q*s.J*shift s.w^2 + s.q*s.M*s.I^2
  last : s.J = s.W+s.I+s.E+shift s.w+s.w 6-alpha s.w+slope s.w
  root : s.eval (shift s.w) = 0
  bracket : ∀ z : ℝ, 0 ≤ z →
    (s.eval z ≤ 0 ↔ z ≤ shift s.w) ∧ (0 ≤ s.eval z ↔ shift s.w ≤ z)

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
