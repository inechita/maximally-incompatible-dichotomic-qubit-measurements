import QubitMeasurements.Seven.Interpolation
import QubitMeasurements.Seven.Exclusions

/-!
# The omitted columns in Appendix I

Tie handling matters here. Zero slacks are prescribed on every retained
word. The remaining rows range over every word not on that list, including
the omitted chamber words. Row and column order are explicit arguments.
-/

namespace QubitSettings.Seven.Census.Interpolation

local notation "W" => Fin 64
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def retained (a : Fin 11) (m : ℕ) := (retain m (template a)).toFinset

theorem mem_retained {a : Fin 11} {m : ℕ} {t : W} :
    t ∈ retained a m ↔ ∃ k : Fin 22, m.testBit k.val = false ∧ tope a k = t := by
  rw [retained, List.mem_toFinset, retain, List.mem_filterMap]
  constructor
  · rintro ⟨⟨s,j⟩, hz, hh⟩
    obtain ⟨hj, hs⟩ := List.mem_zipIdx' hz
    change (if m.testBit j then none else some s) = some t at hh
    cases hb : m.testBit j with
    | true => simp [hb] at hh
    | false =>
      have hst : s = t := by simpa [hb] using hh
      refine ⟨⟨j, by simpa only [template_size] using hj⟩, hb, ?_⟩
      rw [tope_eq]
      exact hs.symm.trans hst
  · rintro ⟨k, hb, rfl⟩
    refine ⟨(tope a k, k.val), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
      exact ⟨by change k.val < _; rw [template_size]; exact k.isLt, (tope_eq a k).symm⟩
    · simp [hb]

/-- An unlisted sign needs a strictly positive coefficient on a deleted
column. This is necessary even if a retained contact has zero price. -/
theorem positive_omission {a : Fin 11} {m : ℕ} {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (retained a m))
    {t : W} (ht : t ∉ retained a m) :
    ∃ k : Fin 22, m.testBit k.val = true ∧ 0 < table a t k := by
  have hs := strict_of_cap hc he
  have hp : 0 < Slack.deficit x t :=
    lt_of_le_of_ne (hs t).1 (fun e => ht ((hs t).2.mp e.symm))
  rw [interpolate_deficit a] at hp
  by_contra! hn
  apply hp.not_ge
  refine Finset.sum_nonpos fun k _ => ?_
  cases hb : m.testBit k.val with
  | false =>
    have hz := (hs (tope a k)).2.mpr (mem_retained.mpr ⟨k, hb, rfl⟩)
    rw [hz, mul_zero]
  | true =>
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn k hb) (hs _).1

/-- A single interpolation column is a quadratic function. -/
theorem column_form (a : Fin 11) (k : Fin 22) :
    ∃ G, ∀ t, form 0 G t = (table a t k : ℝ) := by
  obtain ⟨G, hg⟩ := extend_form a (fun j => if j = k then 1 else 0)
  refine ⟨G, fun t => ?_⟩
  rw [← hg]
  simp [extend, mul_ite]

variable {r n : ℕ}

def restriction (a : Fin 11) (row : Fin r → W) (col : Fin n → Fin 22) (i : Fin r) (j : Fin n) :
    ℤ := table a (row i) (col j)

/-- A presentation of the literal restricted matrix for any order of rows
covering all unlisted words and any selection of omitted columns. -/
noncomputable def presentation (a : Fin 11) (m : ℕ)
    (row : Fin r → W) (col : Fin n → Fin 22)
    (hr : ∀ t ∉ retained a m, ∃ i, row i = t)
    (hd : ∀ j, m.testBit (col j).val = true) :
    Presentation (retained a m) (restriction a row col) := by
  choose G hg using column_form a
  refine ⟨row, hr, fun _ => 0, fun j => G (col j), ?_, fun i j => hg _ _⟩
  intro t ht j
  obtain ⟨k, hk, rfl⟩ := mem_retained.mp ht
  have hne : k ≠ col j := by
    intro h
    rw [h, hd] at hk
    contradiction
  rw [hg, on_chamber, if_neg hne]

/-- The prior 236 exclusions now imply failure of their actual restricted
linear systems with no input assumption about the interpolation columns. -/
theorem rejected_infeasible {e : Entry} (he : e ∈ rejected)
    (row : Fin r → W) (col : Fin n → Fin 22)
    (hr : ∀ t ∉ e.literal, ∃ i, row i = t)
    (hd : ∀ j, e.deleted.testBit (col j).val = true) :
    ¬ Slack.Feasible (restriction e.chamber row col) :=
  (rejected_entry he).1.infeasible (presentation e.chamber e.deleted row col hr hd)

end QubitSettings.Seven.Census.Interpolation
