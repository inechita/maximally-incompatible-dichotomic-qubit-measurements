import QubitMeasurements.Seven.A4Price

/-!
# The original seven-column frame at this one address

The same eleven rays used for the merge all have three-term normals
before restriction. Checking the off-diagonal table, trace and omitted
word directly avoids invoking a frame bound for other chambers.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Cone Interpolation

def triples : Fin 11 → Fin 7 → ℤ :=
  ![![0,1,-1,0,0,0,-1], ![1,1,-1,0,0,0,0], ![0,1,0,-1,1,0,0],
    ![0,0,1,-1,1,0,0], ![1,0,0,0,-1,1,0], ![0,0,0,1,0,-1,1],
    ![0,1,0,0,1,-1,0], ![1,0,1,0,0,0,1], ![1,1,0,0,0,0,1],
    ![1,1,0,0,0,1,0], ![1,1,0,0,1,0,0]]

def coeff7 (a : Fin 11) (i : Fin 7) : ℝ := (triples a i : ℝ)

set_option maxHeartbeats 5000000 in
theorem triple_table : ∀ a : Fin 11,
    (∑ t : Fin 64, Thirteen.digit (checked0006.family.slack a) t) = 16 ∧
    Thirteen.digit (checked0006.family.slack a) 39 = (if a = 2 then 1 else 0) ∧
    (∑ i, triples a i ^ 2) = 3 ∧
    ∀ i j, i ≠ j → checked0006.family.directions a i j = -(triples a i * triples a j) := by
  decide +kernel

def originalSum (u : Fin 7 → V3) (a : Fin 11) : V3 := ∑ i, coeff7 a i • u i

def originalBudget (x : Fin 7 → V3) : ℝ :=
  3 - (∑ i, ‖x i‖ ^ 2) - 2 / 3 * (normSum x) ^ 2

theorem triple_contract {x u : Fin 7 → V3} {c : Fin 11 → ℝ} (hu : Directions x u)
    (hg : Minor.Represents checked0006.family.directions
      (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2)) :
    (∑ a, ∑ b, frame x u a b ^ 2) + (∑ a, c a * ‖originalSum u a‖ ^ 2) =
      (∑ i, ‖x i‖ ^ 2) + 3 * ∑ a, c a := by
  have hv (a : Fin 11) : ‖originalSum u a‖ ^ 2 =
      ∑ i, ∑ j, coeff7 a i * coeff7 a j * inner ℝ (u i) (u j) := by
    rw [← real_inner_self_eq_norm_sq, originalSum, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]
  have ht (a : Fin 11) : ∑ i, coeff7 a i ^ 2 = 3 := by
    unfold coeff7
    exact_mod_cast (triple_table a).2.2.1
  have hr (i : Fin 7) :
      (∑ j, inner ℝ (x i) (x j) * inner ℝ (u i) (u j)) +
        (∑ a, ∑ j, c a * (coeff7 a i * coeff7 a j * inner ℝ (u i) (u j))) =
        ‖x i‖ ^ 2 + ∑ a, c a * coeff7 a i ^ 2 := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 11)), ← Finset.sum_add_distrib,
      Finset.sum_eq_single i]
    · simp [hu.unit, sq]
    · intro j _ hji
      have he := hg i j
      simp only [if_neg hji.symm] at he
      rw [he, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [(triple_table a).2.2.2 i j hji.symm]
      simp [coeff7, mul_assoc]
    · simp
  rw [← frame_square hu]
  simp only [hv, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 11)), ← Finset.sum_add_distrib]
  simp_rw [hr]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ (α := Fin 7))]
  simp only [← Finset.mul_sum, ht]
  rw [Finset.mul_sum]
  simp only [mul_comm _ (3 : ℝ)]

theorem original_identity {x u : Fin 7 → V3} (hu : Directions x u)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (retained 1 606823)) :
    ∃ c : Fin 11 → ℝ, (∀ a, 0 < c a) ∧ Slack.deficit x 39 = 8 * c 2 ∧
      originalBudget x = 2 * errorSq x u + 2 * ∑ a, c a * ‖originalSum u a‖ ^ 2 := by
  let f := checked0006.family
  obtain ⟨b, hp, hg⟩ := f.gram hc he
  let c := fun a => b (f.points a) / 8
  refine ⟨c, fun a => div_pos (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    (by norm_num), ?_, ?_⟩
  · rw [hg.slack, Family.family, Finset.sum_image f.injective.injOn, Finset.sum_eq_single 2]
    · have ht : f.points 2 39 = 1 := by
        change (Thirteen.digit (checked0006.family.slack 2) 39 : ℝ) = 1
        simp [(triple_table 2).2.1]
      rw [ht]
      unfold c
      ring
    · intro a _ ha
      have ht : f.points a 39 = 0 := by
        change (Thirteen.digit (checked0006.family.slack a) 39 : ℝ) = 0
        simp [(triple_table a).2.1, ha]
      rw [ht, mul_zero]
    · simp
  · have ht (a : Fin 11) : ∑ t, f.points a t = 16 := by
      change (∑ t, (Thirteen.digit (checked0006.family.slack a) t : ℝ)) = 16
      exact_mod_cast (triple_table a).1
    have hw : (∑ i, ‖x i‖ ^ 2) = 1 - 2 * ∑ a, c a := by
      rw [hg.trace, Family.family, Finset.sum_image f.injective.injOn, Finset.sum_div, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [ht]; unfold c; ring
    have h := triple_contract (c := c) hu (f.of_expansion hg)
    rw [originalBudget, trace_free hu]
    linarith only [h, hw]

end

end QubitSettings.Seven.Census.Thirteen.A4
