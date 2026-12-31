import QubitMeasurements.Seven.TriplePairSplit

/-! A leaf combines an integer bound for the trace with the loss guarantees of its ten generators. No coordinate or Gram minor is divided out. -/

namespace QubitSettings.Seven.Census.Thirteen.TriplePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4 Interpolation
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}


structure Cut where
  rows : List (SixContacts.Row 7)
  cap : ℤ
  floor : Fin 11 → ℤ

def Cut.receipt (c : Cut) : Receipt := ⟨c.rows,c.floor,fun _ => c.cap⟩

def Cut.Valid (c : Cut) (B : Fan) : Prop :=
  0 < c.cap ∧ c.receipt.Valid ∧ ∀ i,
  1000000 * (∑ a, (B i).coeff a * (2611 * c.cap - 1000 * c.floor a)) ≤
    4609 * c.cap * (B i).lower

instance (c : Cut) (B : Fan) : Decidable (c.Valid B) := by unfold Cut.Valid; infer_instance

def Cut.debit (c : Cut) (u : Fin 7 → V3) (a : Fin 11) :=
  2611 * (c.cap : ℝ) - 1000 * c.floor a - 4609 * c.cap * cost u a

theorem Cut.Valid.pay {c : Cut} {B : Fan} (hc : c.Valid B)
    {u : Fin 7 → V3} (hu : Directions x u) (i : Fin 10) (hg : Good (B i)) :
    (B i).eval (c.debit u) ≤ 0 := by
  have hc0 : (0:ℝ) < c.cap := by exact_mod_cast hc.1
  have hb :
      1000000 * (∑ a, ((B i).coeff a : ℝ) * (2611 * c.cap - 1000 * c.floor a)) ≤
      4609 * (c.cap : ℝ) * (B i).lower := by exact_mod_cast hc.2.2 i
  have hl := mul_le_mul_of_nonneg_left (hg hu)
    (show (0:ℝ) ≤ 4609 * c.cap by positivity)
  have he : (B i).eval (c.debit u) =
      (∑ a, ((B i).coeff a : ℝ) * (2611 * c.cap - 1000 * c.floor a)) -
      4609 * c.cap * (B i).eval (cost u) := by
    unfold Node.eval
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold Cut.debit
    ring
  rw [he]
  linarith only [hb,hl]

theorem Cut.total_debit (c : Cut) (u : Fin 7 → V3) (w : Fin 11 → ℝ) :
    ∑ a, w a * c.debit u a =
      2611 * c.cap * total w - 1000 * (∑ a, w a * (c.floor a : ℝ)) -
        4609 * c.cap * loss w u := by
  simp only [total,loss,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold debit
  ring

theorem Cut.Valid.covered {c : Cut} {B : Fan} (hc : c.Valid B) : Covered B := by
  rintro x w h ⟨t,ht,he⟩ hg
  obtain ⟨u,hu⟩ := directions_exist x
  have hd : (∑ a, w a * c.debit u a) ≤ 0 := by
    rw [he]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ht i) (hc.pay hu i (hg i))
  rw [Cut.total_debit] at hd
  have hb : (∑ a, w a * (c.floor a : ℝ)) ≤ (c.cap : ℝ) * ∑ i, ‖x i‖^2 := by
    rw [Finset.mul_sum]
    exact hc.2.1.bound h
  have hc0 : (0:ℝ) < c.cap := by exact_mod_cast hc.1
  apply h.score hu
  apply le_of_mul_le_mul_left _ hc0
  linarith only [hd,hb]

end

end QubitSettings.Seven.Census.Thirteen.TriplePair
