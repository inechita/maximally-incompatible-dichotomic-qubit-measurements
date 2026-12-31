import QubitMeasurements.Seven.ThirteenFamily
import QubitMeasurements.Seven.MinorChamber

/-!
# Signed Gram directions for the thirteen-contact families

The same signed pair coordinates apply to the whole closed cone.
Exact contacts give simultaneous positivity of all ray coefficients.
Additional tight words may put the tuple on a proper face.
-/

namespace QubitSettings.Seven.Census.Thirteen

open Cone Interpolation

local notation "V3" => EuclideanSpace ℝ (Fin 3)

namespace Family

variable {n : ℕ} {a : Fin 11} {m : ℕ} (f : Family n a m)

def directions : Minor.Directions n :=
  fun r i j => direction (f.codes r) (Minor.index i j)

private theorem index_pairs : ∀ k : Fin 22, k ≠ 0 →
    (pairs k).1 ≠ (pairs k).2 ∧ Minor.index (pairs k).1 (pairs k).2 = k := by
  decide +kernel

/-- Primitivity is witnessed by an off-diagonal entry of the actual array. -/
theorem primitive (r : Fin n) :
    ∃ i j : Fin 7, i ≠ j ∧ |f.directions r i j| = 1 := by
  obtain ⟨k, hk, hu⟩ := (f.fits r).primitive
  obtain ⟨hne, he⟩ := index_pairs k hk
  refine ⟨(pairs k).1, (pairs k).2, hne, ?_⟩
  change |direction (f.codes r) (Minor.index (pairs k).1 (pairs k).2)| = 1
  rw [he]
  exact hu

/-- The primitive direction uses the negative character coefficient.
Divide each weight by eight once, independently of the pair of indices. -/
theorem of_expansion {x : Fin 7 → V3} {c : Vec → ℝ}
    (hg : GramExpansion x f.family c) :
    Minor.Represents f.directions (fun i j => inner ℝ (x i) (x j))
      (fun r => c (f.points r) / 8) (fun i => ‖x i‖ ^ 2) := by
  intro i j
  by_cases h : i = j
  · subst j
    simp
  simp only [if_neg h]
  obtain ⟨hk, hor⟩ := Minor.index_spec i j h
  have hi : inner ℝ (x i) (x j) =
      inner ℝ (x (pairs (Minor.index i j)).1) (x (pairs (Minor.index i j)).2) := by
    rcases hor with h' | h' <;> rw [h']
    exact real_inner_comm _ _
  have hn : (pairs (Minor.index i j)).1 ≠ (pairs (Minor.index i j)).2 := by
    rcases hor with h' | h' <;> rw [h']
    · exact h
    · exact Ne.symm h
  rw [hi, hg.gram _ _ hn, family, Finset.sum_image f.injective.injOn]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold points directions
  rw [(f.fits r).gram _ hk]
  ring

theorem represents {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained a m)) :
    ∃ c : Fin n → ℝ, (∀ r, 0 < c r) ∧
      Minor.Represents f.directions (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2) := by
  obtain ⟨c, hp, hg⟩ := f.gram hc he
  exact ⟨fun r => c (f.points r) / 8,
    fun r => div_pos (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))) (by norm_num),
    f.of_expansion hg⟩

theorem closed {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : ∀ t ∈ retained a m, Slack.deficit x t = 0) :
    ∃ c : Fin n → ℝ, (∀ r, 0 ≤ c r) ∧
      Minor.Represents f.directions (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2) := by
  have hx : Feasible (sectionSpace a m) Finset.univ (Slack.deficit x) := by
    refine ⟨mem_section.mpr ⟨interpolate_deficit a x, he⟩, fun t _ => ?_⟩
    have h := maxSignedSum_le_iff.mp hc (Slack.word t)
    unfold Slack.deficit
    nlinarith [norm_nonneg (∑ i, Slack.word t i • x i)]
  obtain ⟨c, hp, eq⟩ := f.spans _ hx
  exact ⟨fun r => c (f.points r) / 8,
    fun r => div_nonneg (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))) (by norm_num),
    f.of_expansion (gram_expansion eq)⟩

end Family

end QubitSettings.Seven.Census.Thirteen
