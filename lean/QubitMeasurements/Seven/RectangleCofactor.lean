import QubitMeasurements.Seven.RectangleBranchSigns

/-! Divide by two distinct real roots using an exact remainder. Neither the linear nor the quadratic coefficient is used as a divisor. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {q : Quartic} {u v : ℝ}

def Quartic.factorLin (q : Quartic) (u v : ℝ) := u+v-2*q.beta
def Quartic.factorConst (q : Quartic) (u v : ℝ) :=
  q.quad + (u+v)*q.factorLin u v - u*v
def Quartic.factor (q : Quartic) (u v p : ℝ) :=
  p^2+q.factorLin u v*p+q.factorConst u v
def Quartic.remLin (q : Quartic) (u v : ℝ) :=
  q.lin+(u+v)*q.factorConst u v-u*v*q.factorLin u v

theorem Quartic.expand (q : Quartic) (u v p : ℝ) :
    q.P p = (p-u)*(p-v)*q.factor u v p + q.remLin u v*p +
      (q.constTerm-u*v*q.factorConst u v) := by
  rw [q.monic]
  unfold Quartic.factor Quartic.remLin Quartic.factorConst Quartic.factorLin
  ring

theorem Quartic.two_roots (hu : q.P u = 0) (hv : q.P v = 0) (hne : u ≠ v) :
    q.remLin u v = 0 ∧ q.constTerm = u*v*q.factorConst u v := by
  rw [q.expand u v,sub_self,zero_mul,zero_mul,zero_add] at hu
  rw [q.expand u v,sub_self,mul_zero,zero_mul,zero_add] at hv
  have hr : q.remLin u v = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [zero_mul]
    linear_combination hu - hv
  rw [hr,zero_mul,zero_add] at hu
  exact ⟨hr,sub_eq_zero.mp hu⟩

theorem Quartic.factorization (hu : q.P u = 0) (hv : q.P v = 0) (hne : u ≠ v)
    (p : ℝ) : q.P p = (p-u)*(p-v)*q.factor u v p := by
  obtain ⟨hr,hc⟩ := Quartic.two_roots hu hv hne
  rw [q.expand u v,hr,hc,sub_self,zero_mul,add_zero,add_zero]

theorem Quartic.at_roots (hu : q.P u = 0) (hv : q.P v = 0) (hne : u ≠ v) :
    q.dP u = (u-v)*q.factor u v u ∧ q.dP v = (v-u)*q.factor u v v := by
  have h := (Quartic.two_roots hu hv hne).1
  rw [q.dP_eq,q.dP_eq]
  unfold Quartic.remLin at h
  unfold Quartic.factor
  unfold Quartic.factorConst Quartic.factorLin at h ⊢
  constructor <;> linear_combination h

theorem Admissible.factor_neg (hu : Admissible q u) (hv : Admissible q v) (hne : u ≠ v) :
    q.factorConst u v < 0 := by
  have h := hu.const_neg
  rw [(Quartic.two_roots hu.root hv.root hne).2] at h
  exact lt_of_not_ge fun hn => h.not_ge (mul_nonneg (mul_pos hu.pos hv.pos).le hn)

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
