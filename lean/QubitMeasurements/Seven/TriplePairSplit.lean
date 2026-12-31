import QubitMeasurements.Seven.TriplePairNodes

/-! Exact covering by closed dyadic cones. Passing to either child preserves every linear functional of the weight vector. -/

namespace QubitSettings.Seven.Census.Thirteen.TriplePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4 Interpolation
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}


abbrev Fan := Fin 10 → Node

def Blend (w : Fin 11 → ℝ) (B : Fan) : Prop :=
  ∃ t : Fin 10 → ℝ, (∀ i, 0 ≤ t i) ∧
  ∀ f, (∑ a, w a * f a) = ∑ i, t i * (B i).eval f

def Covered (B : Fan) : Prop :=
  ∀ {x w}, Expansion x w → Blend w B → (∀ i, Good (B i)) → normSum x < benchmark

def Mid (p q r : Node) : Prop := ∀ a, 2 * r.coeff a = p.coeff a + q.coeff a

instance (p q r : Node) : Decidable (Mid p q r) := by unfold Mid; infer_instance

theorem Mid.avg {p q r : Node} (h : Mid p q r) (f : Fin 11 → ℝ) :
    2 * r.eval f = p.eval f + q.eval f := by
  simp only [Node.eval,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc,← add_mul]
  congr 1
  exact_mod_cast h a

theorem subdivide {B : Fan} {t : Fin 10 → ℝ} (ht : ∀ i, 0 ≤ t i)
    (he : ∀ f, (∑ a, w a * f a) = ∑ i, t i * (B i).eval f)
    {i j : Fin 10} {r : Node} (hne : i ≠ j)
    (hm : Mid (B i) (B j) r) (hle : t i ≤ t j) :
    Blend w (Function.update B i r) := by
  let s (k : Fin 10) := if k = i then 2 * t i else if k = j then t j - t i else t k
  refine ⟨s, fun k => ?_, fun f => ?_⟩
  · unfold s
    split_ifs
    · exact mul_nonneg (by norm_num) (ht i)
    · exact sub_nonneg.mpr hle
    · exact ht _
  let d := t i * (B j).eval f
  have eq (k : Fin 10) :
      s k * (Function.update B i r k).eval f =
      t k * (B k).eval f + (if k = i then d else 0) - (if k = j then d else 0) := by
    by_cases hki : k = i
    · subst k
      simp [s,hne,d]
      rw [mul_comm (2 : ℝ),mul_assoc,hm.avg,mul_add]
    simp only [s,if_neg hki,Function.update_of_ne hki]
    by_cases hkj : k = j
    · subst k
      simp [d,sub_mul]
    simp [hkj]
  rw [he]
  simp_rw [eq]
  simp [Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem extend {B : Fan} (h : ∀ i, Good (B i)) {r : Node} (hr : Good r)
    (i k : Fin 10) : Good (Function.update B i r k) := by
  by_cases he : k = i
  · rw [he,Function.update_self]
    exact hr
  rw [Function.update_of_ne he]
  exact h _

theorem Covered.split {B : Fan} (i j : Fin 10) {r : Node} (hr : Good r)
    (hne : i ≠ j) (hm : Mid (B i) (B j) r)
    (hl : Covered (Function.update B i r)) (hu : Covered (Function.update B j r)) :
    Covered B := by
  rintro x w h ⟨t,ht,he⟩ hg
  rcases le_total (t i) (t j) with hle | hle
  · exact hl h (subdivide ht he hne hm hle) (extend hg hr i)
  · have hn : Mid (B j) (B i) r := fun a => (hm a).trans (add_comm ..)
    exact hu h (subdivide ht he hne.symm hn hle) (extend hg hr j)

end

end QubitSettings.Seven.Census.Thirteen.TriplePair
