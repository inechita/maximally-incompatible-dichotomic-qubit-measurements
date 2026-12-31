import QubitMeasurements.Seven.RectangleRadialTest

/-! Factor the value at the radial split before using stationarity. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {s : State}

def State.frac (s : State) := alpha s.w / splitMass s.w

structure BasisData (s : State) : Prop where
  rank : RankData s
  q : 0 < s.q
  k : 0 < s.w 0
  z : 0 < s.w 3
  h : 0 < s.w 6
  a : 0 < alpha s.w

theorem Input.basis (h : Input x w) {l m : ℝ} : BasisData (projectState x w l m) :=
  ⟨h.rankData,h.d_sq,h.positive.1,h.positive.2.1,h.positive.2.2.2.2.1,h.alpha_pos⟩

theorem Weak.basis (h : Weak s) (hr : RankData s) : BasisData s :=
  ⟨hr,h.lengths.2.2.1,h.strict.1,h.strict.2.1,h.strict.2.2.2.2.1,h.strict.2.2.2.2.2.2⟩

theorem BasisData.mass (h : BasisData s) : 0 < splitMass s.w := add_pos h.a h.h

theorem BasisData.arm (h : BasisData s) : 0 < s.W := h.a.trans h.rank.domain.2.2.1

theorem BasisData.part (h : BasisData s) :
    s.frac * splitMass s.w = alpha s.w ∧ (1-s.frac)*splitMass s.w = s.w 6 := by
  have he : s.frac * splitMass s.w = alpha s.w := div_mul_cancel₀ _ h.mass.ne'
  refine ⟨he,?_⟩
  rw [sub_mul,one_mul,he,splitMass,alpha]
  ring

theorem BasisData.price (h : BasisData s) :
    s.q*s.M*s.frac*(1-s.frac) = s.w 3*(s.q+s.w 3) := by
  apply mul_left_cancel₀ (pow_pos h.mass 2).ne'
  have he := h.rank.split
  rw [← h.part.1,← h.part.2] at he
  linear_combination -he

theorem BasisData.center (h : BasisData s) :
    s.offset + s.rate*alpha s.w = s.frac*(s.J-s.W) := by
  rw [State.offset,State.rate,← h.part.1]
  have hm := h.rank.domain.1
  have hw := h.arm
  field_simp
  linarith only [congrArg (fun t => s.frac*t) h.rank.circle]

theorem BasisData.path_eq (h : BasisData s) :
    s.M*(s.path*alpha s.w) = splitMass s.w*(s.q+s.w 3) := by
  rw [State.path,div_mul_eq_mul_div,← mul_div_assoc,div_eq_iff (mul_pos h.mass h.z).ne']
  linear_combination -h.rank.split

theorem BasisData.factor (h : BasisData s) :
    s.eval (alpha s.w) = (s.q+s.w 3)*(s.J-s.W)*(s.q*s.W-s.w 3*(s.J-s.W)) := by
  rw [← h.part.1]
  exact curve_at_split h.rank.domain.1 h.rank.circle h.price
    (by rw [h.part.1]; exact h.center) (by rw [h.part.1]; exact h.path_eq)

theorem BasisData.left_sign (h : BasisData s) : s.eval (alpha s.w) < 0 := by
  apply lt_of_not_ge
  intro he
  exact (lt_add_of_pos_right (alpha s.w) h.k).not_ge
    ((h.rank.bracket _ h.a.le).2.mp he)

theorem BasisData.tilt (h : BasisData s) : s.q*s.W < s.w 3*(s.J-s.W) := by
  have hx := h.left_sign
  rw [h.factor] at hx
  apply sub_neg.mp
  exact lt_of_not_ge fun hn => hx.not_ge
    (mul_nonneg (mul_nonneg (add_pos h.q h.z).le (sub_pos.mpr h.rank.domain.2.2.2).le) hn)

theorem BasisData.guard (h : BasisData s) :
    s.q*s.W*s.J*splitMass s.w^2 < alpha s.w*s.w 6*s.M*(s.J-s.W)^2 ∧
    4*s.q*s.W*s.J < s.M*(s.J-s.W)^2 :=
  cut_at_zero h.q h.rank.domain.1 h.rank.domain.2.1 h.arm h.rank.domain.2.2.2
    h.mass h.z rfl h.rank.split h.tilt

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
