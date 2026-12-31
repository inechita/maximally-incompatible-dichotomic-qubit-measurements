import QubitMeasurements.Seven.LossCone

/-! Each terminal needs a common integral Gram factor on just its current
rays. All combinations are evaluated in the same physical frame. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts A4 Interpolation NineGroups
noncomputable section
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "J" => Fin 7
variable {n N : ℕ} {x : J → V3} {w : Fin n → ℝ}

variable {A : Data N} {r : Fin n → Fin N}

def Test (B : Data n) (l : List (Row 7)) : Prop :=
  (∀ i, entry l i i ≤ 100000000) ∧
  ∀ a, 0 ≤ B.credit a ∧ 261060000 * (B.mass a : ℤ) ≤
    price B l a + 153680000 * B.credit a

instance (B : Data n) (l : List (Row 7)) :
    Decidable (Test B l) := by unfold Test; infer_instance

theorem estimate {B : Data n} {l : List (Row 7)} (ht : Test B l)
    (h : Expansion B x w) :
    26106 * NineGroups.total B w ≤ 10000 * (∑ j, ‖x j‖^2) + 15368 * fees B w := by
  have hv (t) : 261060000 * (B.mass t : ℝ) ≤ (price B l t : ℝ) + 153680000 *
      (B.credit t : ℝ) := by exact_mod_cast (ht.2 t).2
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_left (hv t) (h.pos t))
  simp only [mul_left_comm (w _) 261060000,mul_left_comm (w _) 153680000,
    mul_add,Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hcap : (∑ j, (entry l j j : ℝ) * ‖x j‖^2) ≤
      100000000 * ∑ j, ‖x j‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast ht.1 j
  unfold NineGroups.total fees
  linarith only [hs,hcap,h.cross_bound l]

theorem terminal {l : List (Row 7)} (ht : Test (select A r) l) : Proves A r := by
  intro pay x w h
  by_contra! ha
  obtain ⟨u,hu⟩ := directions_exist x
  have hp (i) : 0 ≤ free (select A r) u i := by
    obtain ⟨p,hp⟩ := pay (r i)
    have hv : Valid p (select A r) {i} 0 := by simpa [Valid,select] using hp
    simpa using paid hv h hu
  have hpos : 0 ≤ fees (select A r) w := Finset.sum_nonneg fun a _ =>
    mul_nonneg (h.pos a) (by exact_mod_cast (ht.2 a).1)
  have h0 : 0 ≤ ∑ a, w a * free (select A r) u a :=
    Finset.sum_nonneg fun a _ => mul_nonneg (h.pos a) (hp a)
  have he : (∑ a, w a * free (select A r) u a) =
      3 * (∑ a, w a * ordinary (select A r) u a) - fees (select A r) w := by
    simp only [free,fees,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    simp only [mul_left_comm]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ha) 2
  have hf := h.frame hu
  unfold originalBudget at hf
  linarith only [hs,h.trace,he,hf,estimate ht h,hpos,h0]

end

end QubitSettings.Seven.Census.Thirteen.Loss
