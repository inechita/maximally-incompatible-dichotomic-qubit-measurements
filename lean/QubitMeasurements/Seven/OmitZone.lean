import QubitMeasurements.Seven.OmitSpan

/-! The closed small-deficit region and its elementary length bounds. These estimates do not require a chosen square root. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Zone (x : Fin 7 → V3) : Prop where
  input : Omissions.Input x
  score : benchmark ≤ normSum x
  small : D x ≤ 3/1000

variable {x : Fin 7 → V3}

theorem Zone.sum (h : Zone x) :
    S x ≤ 138403/1000000 ∧ 3946/10000 + 3/2*S x ≤ lengths x := by
  have hq := budget h.input h.score
  have hs := lengths_lower h.input h.score
  rw [sum_norm] at hq
  unfold excess shift at hs
  have hs' : 173205/100000 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  constructor <;> linarith only [hq,hs,h.small,hs',sq_nonneg ‖common x‖]

theorem control_lengths {a b c : ℝ} (hm : a^2+b^2+c^2 ≤ 138403/1000000)
    (hl : 3946/10000+3/2*(a^2+b^2+c^2) ≤ a+b+c) :
    1 ≤ 11*a ∧ a ≤ 31/100 ∧ 1 ≤ 47*(a*b) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! ht
    linarith only [hl,hm,ht,sq_nonneg (a-1/11),sq_nonneg (b-255/1000),sq_nonneg (c-255/1000)]
  · by_contra! ht
    linarith only [hl,hm,ht,sq_nonneg (a-31/100),sq_nonneg (b-145/1000),sq_nonneg (c-145/1000)]
  · linarith only [hl,hm,sq_nonneg (a+b-3/10),sq_nonneg (c-3/10)]

theorem Zone.sizes (h : Zone x) : 54/100 ≤ lengths x ∧ lengths x ≤ 645/1000 ∧
    -(4/100) ≤ shift x ∧ shift x ≤ 28/1000 := by
  have hs := lengths_upper x
  have ht := h.sum.2
  have hu := h.sum.1
  have hl : 54/100 ≤ lengths x := by
    by_contra! hn
    linarith only [ht,hs,hn,sq_nonneg (lengths x-54/100)]
  unfold shift
  refine ⟨hl,?_,?_,?_⟩ <;>
    linarith only [hu,hs,hl,sq_nonneg (lengths x-54/100),sq_nonneg (lengths x-645/1000)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
