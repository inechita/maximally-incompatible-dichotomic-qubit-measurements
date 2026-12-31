import QubitMeasurements.Basic

/-!
# Strict-slack certificates for seven vectors

Maley, *Seven Binary Qubit Measurements*, Proposition 4.1. In the restricted
interpolation matrix the rows range over all unlisted words and the columns
over omitted chamber words. A positive test only certifies a linear system.
A balanced pair of lists gives a second way of checking an obstruction
directly on the signs, without trusting a precomputed interpolation table.
-/

namespace QubitSettings.Seven.Slack

variable {m n : ℕ}

/-- Strict linear feasibility, without any rank or realization assertion. -/
def Feasible (W : Fin m → Fin n → ℤ) : Prop :=
  ∃ v : Fin n → ℝ, ∀ i, 0 < ∑ j, (W i j : ℝ) * v j

/-- A primal witness on the omitted columns. -/
def Positive (W : Fin m → Fin n → ℤ) (v : Fin n → ℤ) : Prop :=
  ∀ i, 0 < ∑ j, W i j * v j

/-- A nonzero, nonnegative left null vector on the unlisted rows. -/
def Obstruction (W : Fin m → Fin n → ℤ) (y : Fin m → ℤ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧ ∀ j, ∑ i, y i * W i j = 0

instance (W : Fin m → Fin n → ℤ) (v : Fin n → ℤ) : Decidable (Positive W v) := by
  unfold Positive
  infer_instance

instance (W : Fin m → Fin n → ℤ) (y : Fin m → ℤ) : Decidable (Obstruction W y) := by
  unfold Obstruction
  infer_instance

theorem Positive.feasible {W : Fin m → Fin n → ℤ} {v : Fin n → ℤ} (h : Positive W v) :
    Feasible W := by
  refine ⟨fun j => (v j : ℝ), fun i => ?_⟩
  change 0 < ∑ j, (W i j : ℝ) * (v j : ℝ)
  exact_mod_cast h i

theorem Obstruction.infeasible {W : Fin m → Fin n → ℤ} {y : Fin m → ℤ}
    (h : Obstruction W y) : ¬ Feasible W := by
  obtain ⟨hn, ⟨k, hk⟩, hz⟩ := h
  rintro ⟨v, hv⟩
  have hc (j : Fin n) : ∑ i, (y i : ℝ) * (W i j : ℝ) = 0 := by exact_mod_cast hz j
  have hp : 0 < ∑ i, (y i : ℝ) * ∑ j, (W i j : ℝ) * v j :=
    Finset.sum_pos' (fun i _ => mul_nonneg (by exact_mod_cast hn i) (hv i).le)
      ⟨k, Finset.mem_univ _, mul_pos (by exact_mod_cast hk) (hv k)⟩
  simp_rw [Finset.mul_sum, ← mul_assoc] at hp
  rw [Finset.sum_comm] at hp
  simp only [← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hp

/-- Column zero is the most significant bit. The representative in each
antipodal pair has a zero in that position. -/
def word (a : Fin 64) (i : Fin 7) : ℤˣ :=
  if a.val.testBit (6 - i.val) then -1 else 1

/-- The two lists have equal sums of every quadratic sign feature. -/
def Balanced (a b : Fin n → Fin 64) : Prop :=
  ∀ i j : Fin 7, (∑ r, (word (a r) i : ℤ) * (word (a r) j : ℤ)) =
    ∑ r, (word (b r) i : ℤ) * (word (b r) j : ℤ)

instance (a b : Fin n → Fin 64) : Decidable (Balanced a b) := by
  unfold Balanced
  infer_instance

local notation "V" => EuclideanSpace ℝ (Fin 3)

noncomputable def deficit (x : Fin 7 → V) (a : Fin 64) : ℝ :=
  1 - ‖∑ i, word a i • x i‖ ^ 2

private lemma energy (x : Fin 7 → V) (a : Fin n → Fin 64) :
    (∑ r, ‖∑ i, word (a r) i • x i‖ ^ 2) =
      ∑ i, ∑ j, ((∑ r, (word (a r) i : ℤ) * (word (a r) j : ℤ) : ℤ) : ℝ) *
        inner ℝ (x i) (x j) := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right,
    Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
  rw [real_inner_comm (x j) (x i)]
  ring

theorem Balanced.total {a b : Fin n → Fin 64} (h : Balanced a b) (x : Fin 7 → V) :
    (∑ r, deficit x (a r)) = ∑ r, deficit x (b r) := by
  unfold Balanced at h
  simp only [deficit, Finset.sum_sub_distrib, energy, h]

/-- Under the cap, tightness of every word on one side forces tightness
on the other. This test uses the full set of tight signs, including ties
of zero price. -/
theorem Balanced.force {a b : Fin n → Fin 64} (h : Balanced a b) {x : Fin 7 → V}
    (hc : maxSignedSum x ≤ 1) (ht : ∀ r, deficit x (b r) = 0) :
    ∀ r, deficit x (a r) = 0 := by
  have hz := h.total x
  simp only [ht, Finset.sum_const_zero] at hz
  have hn (r : Fin n) : 0 ≤ deficit x (a r) := by
    have hu := maxSignedSum_le_iff.mp hc (word (a r))
    unfold deficit
    nlinarith [norm_nonneg (∑ i, word (a r) i • x i)]
  exact fun r => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz r
    (Finset.mem_univ _)

end QubitSettings.Seven.Slack
