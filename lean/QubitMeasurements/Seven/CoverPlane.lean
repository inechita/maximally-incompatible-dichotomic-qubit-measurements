import QubitMeasurements.Seven.CoverConvex

/-! Each rule selects a necessary inequality. A tangent to the pivot and a supporting line for the norm give an affine right side. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Weights where
  f : ℕ
  m : ℕ
  g : ℕ
  h : ℕ
  e : ℕ
  b : ℕ
  z : ℕ

inductive Rule where
  | mark | small | other | triple | plain | price
deriving DecidableEq

def weights : Rule → Weights
  | .mark   => ⟨100,0,0,0,0,29,0⟩
  | .small  => ⟨0,1000,0,0,0,77,0⟩
  | .other  => ⟨100,100,0,0,0,54,0⟩
  | .triple => ⟨0,100,100,0,0,54,0⟩
  | .plain  => ⟨25000,25000,25000,25000,0,47767,0⟩
  | .price  => ⟨150000,145625,150000,150000,1860,270977,13470⟩

def Needed (w : Weights) (a d n : ℝ) : Prop :=
  w.b * hyp 1 a + w.z * (d+n) ≤
    w.f * edge (co d) a + w.m * pivotLen d n + w.g * edge a n + w.h * high a d + w.e * a

theorem Trial.needs {a d n : ℝ} (x : Trial a d n) (k : Rule) (h : k = .price → Central a d n) :
    Needed (weights k) a d n := by
  have hp := x.plain
  unfold cut at hp
  cases k <;> norm_num [Needed,weights]
  · linarith only [x.mark]
  · linarith only [x.small]
  · linarith only [x.other]
  · linarith only [x.triple]
  · linarith only [hp]
  · exact x.coupled (h rfl)

theorem pivot_plane {d n : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (hn : 0 ≤ n) (hn' : n ≤ 1)
    (r s : ℝ) : 2*r*pivotLen d n + 2*s*(r*d+n) ≤ r^2+1+s^2 := by
  unfold pivotLen
  linarith only [sq_nonneg (r * co d - co n),sq_nonneg (r*d+n-s),
    congrArg (fun w => r^2*w) (co_circle hd hd'),co_circle hn hn']

def Below (w : Weights) (r s p q a d n : ℝ) : Prop :=
  2*r*(w.f*edge (co d) a + w.g*edge a n + w.h*high a d + w.e*a) + w.m*(r^2+1+s^2) <
    2*r*(w.b*(p+q*a) + w.z*(d+n)) + w.m*2*s*(r*d+n)

variable {w : Weights} {a d n r s p q : ℝ}

theorem Below.refutes (h : Below w r s p q a d n) (hr : 0 ≤ r) (hp : p^2+q^2 ≤ 1)
    (x : Trial a d n) (y : Needed w a d n) : False := by
  have he := pivot_plane (show 0 ≤ d by linarith only [x.D.1]) x.D.2
    (show 0 ≤ n by linarith only [x.N.1]) x.N.2 r s
  have hM := support_norm (x:=1) (y:=a) hp
  unfold Below at h
  unfold Needed at y
  linarith only [h,mul_le_mul_of_nonneg_left y hr,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg w.m),
    mul_le_mul_of_nonneg_left hM (show 0 ≤ r * w.b by positivity)]

end

end QubitSettings.Seven.Census.Thirteen.Doubled
