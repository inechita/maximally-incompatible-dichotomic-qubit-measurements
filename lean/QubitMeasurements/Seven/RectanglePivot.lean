import QubitMeasurements.Seven.RectangleQuartic

/-! The positive denominator and the quartic follow from the two lengths and the balance equations. No assumption on the number of roots is used. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

structure PivotData (q : Quartic) (a b l p : ℝ) : Prop where
  hinge : 0 < q.H
  k : 0 < q.k
  short : 0 < b
  long : b < a
  price : 0 < l
  slack : l < b
  pivot : p = a*b+b^2+q.k
  normal : q.beta*l = a*p
  length : q.H*b^2*(a^2-b^2-2*q.k) = q.k^2
  gap : q.G = (a+b)^2-2*a*l

variable {q : Quartic} {a b l p : ℝ} {s : State}

theorem Weak.pivot_data (h : Weak s) : PivotData s.quartic s.a s.b s.l s.pivot := by
  have hp : 0 < s.H :=
    add_pos (add_pos_of_pos_of_nonneg h.lengths.2.2.1 h.lengths.2.2.2.1)
      (mul_pos (by norm_num) (add_pos h.strict.2.2.2.1 h.strict.2.2.2.2.2.1))
  refine ⟨hp,h.strict.1,h.lengths.1,h.lengths.2.1,h.order.1.trans_le h.order.2.1,
    h.order.2.2.1,rfl,?_,h.lengthEq,h.gapEq⟩
  change (1-s.H)*s.l = s.a*(s.a*s.b+s.b^2+s.w 0)
  have hn := h.normal
  unfold State.f at hn
  linear_combination hn

theorem PivotData.x_eq (h : PivotData q a b l p) : q.X p = b*(a+b) := by
  rw [Quartic.X,h.pivot]
  ring

theorem PivotData.pos (h : PivotData q a b l p) : 0 < p := by
  rw [h.pivot]
  exact add_pos (add_pos (mul_pos (h.short.trans h.long) h.short)
    (pow_pos h.short 2)) h.k

theorem PivotData.beta (h : PivotData q a b l p) : 0 < q.beta :=
  pos_of_mul_pos_left ((mul_pos (h.short.trans h.long) h.pos).trans_eq h.normal.symm) h.price.le

theorem PivotData.diff (h : PivotData q a b l p) : (a*b)^2-(b^2+q.k)^2 = q.c := by
  unfold Quartic.c Quartic.beta
  rw [eq_div_iff h.hinge.ne']
  linear_combination h.length

theorem PivotData.numerator (h : PivotData q a b l p) : q.A p = 2*p*(a*b) := by
  rw [Quartic.A,h.pivot,← h.diff]
  ring

theorem PivotData.denominator (h : PivotData q a b l p) : q.B p = 2*p*b^2 := by
  rw [Quartic.B,h.pivot,← h.diff]
  ring

theorem PivotData.root (h : PivotData q a b l p) : q.P p = 0 := by
  rw [Quartic.P,h.numerator,h.denominator,h.x_eq]
  linear_combination 2*p*q.beta*b^2*h.gap - 4*p*a*b^2*h.normal

theorem PivotData.admissible (h : PivotData q a b l p) : Admissible q p := by
  refine ⟨h.hinge,h.beta,h.k,?_,?_,?_,h.root⟩
  · rw [h.x_eq]
    exact mul_pos h.short (add_pos (h.short.trans h.long) h.short)
  · rw [h.denominator]
    exact mul_pos (mul_pos (by norm_num) h.pos) (pow_pos h.short 2)
  · rw [h.numerator,h.denominator]
    have ht := mul_lt_mul_of_pos_left h.slack h.beta
    rw [h.normal] at ht
    linarith only [mul_lt_mul_of_pos_left ht (mul_pos h.pos h.short)]

theorem Input.pivot_data (h : Input x w) {l m : ℝ} (hb : Balance x l m) :
    PivotData (projectState x w l m).quartic ‖x 0‖ ‖x 1‖ l (projectState x w l m).pivot :=
  (h.weak hb).pivot_data

theorem Input.pivot_root (h : Input x w) {l m : ℝ} (hb : Balance x l m) :
    Admissible (projectState x w l m).quartic (projectState x w l m).pivot :=
  (h.pivot_data hb).admissible

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
