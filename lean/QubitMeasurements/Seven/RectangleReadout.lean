import QubitMeasurements.Seven.RectangleRecovery

/-! Explicit four-coordinate reconstruction. Select each positive radial or shift root by proving the sign of its completed square. The middle coefficient can have either sign. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def positiveSolution (A B C : ℝ) := (Real.sqrt (B^2+4*A*C)-B)/(2*A)

theorem solve_positive {A B C y : ℝ} (ha : 0 < A) (hc : 0 < C) (hy : 0 < y)
    (he : A*y^2+B*y=C) : positiveSolution A B C = y := by
  have hs : 0 < 2*A*y+B := by
    apply pos_of_mul_pos_left _ hy.le
    linarith only [he,hc,mul_pos ha (pow_pos hy 2)]
  have hd : B^2+4*A*C = (2*A*y+B)^2 := by
    rw [← he]
    ring
  rw [positiveSolution,hd,Real.sqrt_sq hs.le,div_eq_iff (mul_pos (by norm_num) ha).ne']
  ring

structure Axes4 where
  q : ℝ
  M : ℝ
  W : ℝ
  alpha : ℝ

def State.axes4 (s : State) : Axes4 := ⟨s.q,s.M,s.W,alpha s.w⟩

variable (y : Axes4)
def Axes4.J := 1-y.q-y.M
def Axes4.t := positiveSolution y.J (y.J*y.M) (y.M*y.W*(y.J-y.W))
def Axes4.h := y.t-y.alpha
def Axes4.z := positiveSolution (y.t^2) (y.t^2*y.q) (y.alpha*y.h*y.q*y.M)
def Axes4.intercept := y.J*y.alpha/y.W
def Axes4.rate := y.J*y.t/(y.M*y.W)
def Axes4.path := y.h*y.q/(y.t*y.z)
def Axes4.shift :=
  positiveSolution (y.M*y.J*y.path^2+y.q*y.J+y.q*y.M*y.rate^2)
    (y.q*y.M*(2*y.intercept*y.rate+y.J*(1+y.path-y.rate)))
    (y.q*y.M*y.intercept*(y.J-y.intercept))

variable {s : State}

theorem BasisData.t_eq (h : BasisData s) : s.axes4.t = splitMass s.w := by
  change positiveSolution s.J (s.J*s.M) (s.M*s.W*(s.J-s.W)) = _
  have hp := h.rank.domain
  refine solve_positive hp.2.1
    (mul_pos (mul_pos hp.1 h.arm) (sub_pos.mpr hp.2.2.2)) h.mass ?_
  linear_combination h.rank.circle

theorem BasisData.h_eq (h : BasisData s) : s.axes4.h = s.w 6 := by
  rw [Axes4.h,h.t_eq]
  change splitMass s.w-alpha s.w = s.w 6
  unfold splitMass alpha
  ring

theorem BasisData.z_eq (h : BasisData s) : s.axes4.z = s.w 3 := by
  rw [Axes4.z,h.t_eq,h.h_eq]
  change positiveSolution (splitMass s.w^2) (splitMass s.w^2*s.q)
    (alpha s.w*s.w 6*s.q*s.M) = _
  refine solve_positive (pow_pos h.mass 2)
    (mul_pos (mul_pos (mul_pos h.a h.h) h.q) h.rank.domain.1) h.z ?_
  linear_combination h.rank.split

theorem BasisData.rate_eq (h : BasisData s) : s.axes4.rate = s.rate := by
  rw [Axes4.rate,h.t_eq]
  rfl

theorem BasisData.path_exact (h : BasisData s) : s.axes4.path = s.path := by
  rw [Axes4.path,h.t_eq,h.h_eq,h.z_eq]
  rfl

theorem BasisData.shift_exact (h : BasisData s) : s.axes4.shift = shift s.w := by
  rw [Axes4.shift,h.path_exact,h.rate_eq]
  change positiveSolution (s.M*s.J*s.path^2+s.q*s.J+s.q*s.M*s.rate^2)
    (s.q*s.M*(2*s.offset*s.rate+s.J*(1+s.path-s.rate)))
    (s.q*s.M*s.offset*(s.J-s.offset)) = _
  have hm := h.rank.domain.1
  have hj := h.rank.domain.2.1
  have hq := h.q
  have ho : 0 < s.offset := div_pos (mul_pos hj h.a) h.arm
  have ha : s.offset < s.J :=
    (div_lt_iff₀ h.arm).mpr (mul_lt_mul_of_pos_left h.rank.domain.2.2.1 hj)
  exact solve_positive (by positivity)
    (mul_pos (mul_pos (mul_pos hq hm) ho) (sub_pos.mpr ha)) (add_pos h.a h.k)
    (sub_eq_zero.mp h.rank.root)

def Axes4.C := y.W-y.t
def Axes4.U := y.t*y.z*(y.q+y.z)/(y.h*y.q)-y.z
def Axes4.V := y.t*y.z*(y.q+y.z)/(y.alpha*y.q)-y.z
def Axes4.E := y.J-y.W-y.intercept+y.alpha-y.h-(1+y.path+y.rate)*y.shift
def Axes4.H := y.q+y.E+2*(y.path*y.shift)
def Axes4.k := y.shift-y.alpha
def Axes4.G := y.intercept+y.rate*y.shift-y.path*y.shift-y.shift
def Axes4.quartic : Quartic := ⟨y.H,y.k,y.G⟩
def Axes4.remaining :=
  Real.sqrt y.q+Real.sqrt y.E+Real.sqrt y.C+Real.sqrt y.U+Real.sqrt y.V
def Axes4.score (p : ℝ) := y.quartic.pair p+y.remaining

theorem BasisData.C_eq (h : BasisData s) : s.axes4.C = s.C := by
  rw [Axes4.C,h.t_eq]
  exact add_sub_cancel_right _ _

theorem Weak.U_eq (h : Weak s) (r : RankData s) : s.axes4.U = s.U := by
  have hd := h.basis r
  rw [Axes4.U,hd.t_eq,hd.z_eq,hd.h_eq]
  exact sub_eq_iff_eq_add.mpr
    ((div_eq_iff (mul_pos hd.h hd.q).ne').mpr (h.left.symm.trans (mul_comm _ _)))

theorem Weak.V_eq (h : Weak s) (r : RankData s) : s.axes4.V = s.V := by
  have hd := h.basis r
  rw [Axes4.V,hd.t_eq,hd.z_eq]
  exact sub_eq_iff_eq_add.mpr
    ((div_eq_iff (mul_pos hd.a hd.q).ne').mpr (h.right.symm.trans (mul_comm _ _)))

theorem Weak.E_eq (h : Weak s) (r : RankData s) : s.axes4.E = s.E := by
  have hd := h.basis r
  rw [Axes4.E,hd.h_eq,hd.rate_eq,hd.path_exact,hd.shift_exact]
  exact (h.second_eq r).symm

theorem Weak.slope_exact (h : Weak s) (r : RankData s) :
    s.path*shift s.w = slope s.w := by
  have hd := h.basis r
  rw [State.path,div_mul_eq_mul_div,div_eq_iff (mul_pos hd.mass hd.z).ne']
  linear_combination -h.singleton

theorem Weak.coefficients (h : Weak s) (r : RankData s) :
    s.axes4.quartic = s.quartic := by
  have hd := h.basis r
  have hh : s.axes4.H = s.H := by
    rw [Axes4.H,h.E_eq r,hd.path_exact,hd.shift_exact,h.slope_exact r]
    rfl
  have hk : s.axes4.k = s.w 0 := by
    rw [Axes4.k,hd.shift_exact,shift]
    exact add_sub_cancel_left _ _
  have hg : s.axes4.G = s.G := by
    rw [Axes4.G,hd.rate_eq,hd.path_exact,hd.shift_exact,h.slope_exact r]
    change s.offset+s.rate*shift s.w-slope s.w-shift s.w = s.G
    rw [← hd.intercept,State.I]
    ring
  rw [Axes4.quartic,hh,hk,hg]
  rfl

theorem Weak.remaining_eq (h : Weak s) (r : RankData s) :
    s.axes4.remaining = s.remaining := by
  rw [Axes4.remaining,h.E_eq r,(h.basis r).C_eq,h.U_eq r,h.V_eq r]
  rfl

theorem Weak.readout (h : Weak s) (r : RankData s) :
    Admissible s.axes4.quartic s.pivot ∧ s.axes4.quartic.short s.pivot = s.b ∧
    s.axes4.score s.pivot = s.score := by
  rw [Axes4.score,h.coefficients r,h.remaining_eq r]
  exact ⟨h.pivot_data.admissible,h.pivot_data.recover.1,
    congrArg (· + s.remaining) h.pivot_data.recover.2⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
