import QubitMeasurements.Seven.ConeChamber
import QubitMeasurements.Seven.PositiveInventory

/-!
# Ordered omitted samples and the full slack cone

The record matrix uses every unlisted word and every deleted chamber
position, in increasing order. Its real coefficient space is in bijection
with the section of quadratic sign functions vanishing at the retained
samples. Weak inequalities allow additional contacts. Strict inequalities
give exactly the proposed list.
-/

namespace QubitSettings.Seven.Census.Cone

open Interpolation

noncomputable def full (e : Positive.Record) (v : Fin e.omitted.card → ℝ) (t : Word) : ℝ :=
  ∑ j, (table e.chamber t (e.omitted.orderEmbOfFin rfl j) : ℝ) * v j

variable {e : Positive.Record} {v : Fin e.omitted.card → ℝ}

/-- The deleted chamber samples recover v, even when some entries are zero. -/
theorem full_sample (e : Positive.Record) (v : Fin e.omitted.card → ℝ)
    (k : Fin e.omitted.card) :
    full e v (tope e.chamber (e.omitted.orderEmbOfFin rfl k)) = v k := by
  simp [full, on_chamber, ite_mul]

theorem full_injective (e : Positive.Record) : Function.Injective (full e) := by
  intro v w h
  funext k
  rw [← full_sample e v k, h, full_sample]

theorem full_mem (e : Positive.Record) (v : Fin e.omitted.card → ℝ) :
    full e v ∈ sectionSpace e.chamber e.deleted := by
  have h : full e v = ∑ j, v j • liftZ (col e.chamber (e.omitted.orderEmbOfFin rfl j)) := by
    funext t
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h]
  apply Submodule.sum_mem
  intro j _
  have hj := e.omitted.orderEmbOfFin_mem rfl j
  exact Submodule.smul_mem _ _ (col_ray (a := e.chamber) (m := e.deleted)
    (k := e.omitted.orderEmbOfFin rfl j) (Finset.mem_filter.mp hj).2).1.1

theorem full_retained {t : Word} (ht : t ∈ retained e.chamber e.deleted) :
    full e v t = 0 :=
  (mem_section.mp (full_mem e v)).2 t ht

theorem full_recover {x : Vec} (hx : x ∈ sectionSpace e.chamber e.deleted) :
    full e (fun j => x (tope e.chamber (e.omitted.orderEmbOfFin rfl j))) = x := by
  funext t
  obtain ⟨he, hz⟩ := mem_section.mp hx
  let f : Fin 22 → ℝ := fun k => (table e.chamber t k : ℝ) * x (tope e.chamber k)
  have hs : ∑ k ∈ e.omitted, f k = ∑ k, f k := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro k _ hk
    have hb : e.deleted.testBit k.val = false := by
      simpa [Positive.Record.omitted] using hk
    unfold f
    rw [hz _ (mem_retained.mpr ⟨k, hb, rfl⟩), mul_zero]
  have hr : ∑ k ∈ Finset.univ.image (e.omitted.orderEmbOfFin rfl), f k = x t := by
    rw [Finset.image_orderEmbOfFin_univ, hs]
    exact (he t).symm
  rw [Finset.sum_image (e.omitted.orderEmbOfFin rfl).injective.injOn] at hr
  exact hr

theorem range_full (e : Positive.Record) :
    Set.range (full e) = (sectionSpace e.chamber e.deleted : Set Vec) := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact full_mem e v
  · intro hx
    exact ⟨_, full_recover hx⟩

theorem full_row (e : Positive.Record) (v : Fin e.omitted.card → ℝ)
    (i : Fin e.outside.card) :
    full e v (e.outside.orderEmbOfFin rfl i) = ∑ j, (e.matrix i j : ℝ) * v j := rfl

private theorem outside_iff (e : Positive.Record) (t : Word) :
    t ∉ retained e.chamber e.deleted ↔ ∃ i, e.outside.orderEmbOfFin rfl i = t := by
  change _ ↔ t ∈ Set.range (e.outside.orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  simp [Positive.Record.outside]

theorem matrix_nonneg_iff :
    (∀ i, 0 ≤ ∑ j, (e.matrix i j : ℝ) * v j) ↔
    Feasible (sectionSpace e.chamber e.deleted) Finset.univ (full e v) := by
  constructor
  · refine fun h => ⟨full_mem e v, fun t _ => ?_⟩
    by_cases ht : t ∈ retained e.chamber e.deleted
    · exact (full_retained ht).ge
    obtain ⟨i, rfl⟩ := (outside_iff e t).mp ht
    exact h i
  · exact fun h i => h.2 _ (Finset.mem_univ (e.outside.orderEmbOfFin rfl i))

theorem matrix_pos_iff :
    (∀ i, 0 < ∑ j, (e.matrix i j : ℝ) * v j) ↔
    Strict (full e v) (retained e.chamber e.deleted) := by
  constructor
  · intro h t
    by_cases ht : t ∈ retained e.chamber e.deleted
    · exact ⟨(full_retained ht).ge, iff_of_true (full_retained ht) ht⟩
    obtain ⟨i, rfl⟩ := (outside_iff e t).mp ht
    exact ⟨(h i).le, iff_of_false (h i).ne' ht⟩
  · intro h i
    have ht := (outside_iff e _).mpr ⟨i, rfl⟩
    obtain ⟨hn, hz⟩ := h (e.outside.orderEmbOfFin rfl i)
    exact lt_of_le_of_ne hn (fun he => ht (hz.mp he.symm))

/-- Every point of the closed system, including zero and all proper faces. -/
theorem matrix_spanned (h : ∀ i, 0 ≤ ∑ j, (e.matrix i j : ℝ) * v j) :
    ∃ c : Vec → ℝ, (∀ r ∈ lifted (rays e.chamber e.deleted), 0 ≤ c r) ∧
      full e v = ∑ r ∈ lifted (rays e.chamber e.deleted), c r • r :=
  (complete e.chamber e.deleted).spans _ (matrix_nonneg_iff.mp h)

/-- At a strict solution every returned generator may have positive weight
in the same decomposition. -/
theorem matrix_strictly_spanned (h : ∀ i, 0 < ∑ j, (e.matrix i j : ℝ) * v j) :
    ∃ c : Vec → ℝ, (∀ r ∈ lifted (rays e.chamber e.deleted), 0 < c r) ∧
      full e v = ∑ r ∈ lifted (rays e.chamber e.deleted), c r • r := by
  have hc := complete e.chamber e.deleted
  exact strict_coefficients (fun r hr => (hc.rays r hr).1)
    (fun r hr => (mem_section.mp (hc.rays r hr).1.1).2) hc.spans (full_mem e v)
    (matrix_pos_iff.mp h)

end QubitSettings.Seven.Census.Cone
