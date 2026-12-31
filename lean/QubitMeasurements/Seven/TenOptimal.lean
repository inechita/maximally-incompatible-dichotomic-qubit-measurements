import QubitMeasurements.Seven.TenEndpoint

/-!
# Cutting cases by strict suboptimality

A case can be removed after proving that no tuple on it attains R 7,
even when its direct comparison with the explicit score is unavailable.
The existence argument uses a selected optimizer only for the value.
The equality argument still applies to every optimizer.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten

open ContactRank (contacts)
open Transport (Exact)
local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem selected_alternative :
    R 7 = benchmark ∨ (benchmark < R 7 ∧
      ∃ k ∈ keyList, ∃ y : Fin 7 → V,
        maxSignedSum y = 1 ∧ normSum y = R 7 ∧ Exact y (unpack k)) := by
  rcases benchmark_le_R.eq_or_lt with h|h
  · exact .inl h.symm
  refine .inr ⟨h,?_⟩
  obtain ⟨x,hc,hl,_,_,_,he,hf,_⟩ := ContactRank.selected
  have low : 12 ≤ (contacts x).card := hf.1
  have ht : (contacts x).card = 12 := by
    by_contra hn
    by_cases hm : (contacts x).card = 13
    · exact (Loss.thirteen hc.le he hm).ne hl
    exact h.not_ge (hl.symm.trans_le (Eight.score hc.le he (by omega)).1)
  obtain ⟨k,hk,σ,d,hs⟩ := positive hc.le (deletion_gap.trans_eq hl.symm) he ht
  have hr := Transport.switch_related σ d x
  refine ⟨k,hk,Transport.switch σ d x,hr.cap.trans hc,hr.length.trans hl,?_⟩
  rw [Transport.exact_switch_iff,hs]
  exact he

/-- Excluding all twelve-contact optimizers implies the value first.
Only then can the strict comparisons be expressed using the explicit score. -/
theorem optimizer_iff : Remaining (· < benchmark) ↔ Remaining (· < R 7) := by
  refine ⟨fun h k hk y hc he => (h k hk y hc he).trans_le benchmark_le_R,?_⟩
  intro h
  rcases selected_alternative with hv|⟨_,k,hk,y,hc,hl,he⟩
  · rw [← hv]
    exact h
  · exact ((h k hk y hc.le he).ne hl).elim

variable {keep : ℕ → Prop}

/-- Removed keys cannot realize a larger value. A tie at the benchmark
on the retained keys is permitted in this value-only equivalence. -/
theorem partial_value_iff
    (cut : ∀ k ∈ keyList, ¬ keep k → Nine.Canonical (· < R 7) k) :
    R 7 = 4 / 3 + 1 / √3 ↔ Restricted keep (· ≤ benchmark) := by
  refine ⟨fun hv k hk _ => value_iff.mp hv k hk,?_⟩
  intro h
  rcases selected_alternative with hv|⟨hg,k,hk,y,hc,hl,he⟩
  · exact hv.trans benchmark_eq
  by_cases hu : keep k
  · exact (hg.not_ge (hl.symm.trans_le (h k hk hu y hc.le he))).elim
  · exact ((cut k hk hu y hc.le he).ne hl).elim

theorem partial_strict_iff
    (cut : ∀ k ∈ keyList, ¬ keep k → Nine.Canonical (· < R 7) k) :
    Remaining (· < benchmark) ↔ Restricted keep (· < benchmark) := by
  refine ⟨fun h k hk _ => h k hk,?_⟩
  intro h
  refine optimizer_iff.mpr ((optimizer_split cut).mpr ?_)
  intro k hk hu y hc he
  exact (h k hk hu y hc he).trans_le benchmark_le_R

theorem partial_classification_iff
    (cut : ∀ k ∈ keyList, ¬ keep k → Nine.Canonical (· < R 7) k) :
    (R 7 = 4 / 3 + 1 / √3 ∧
      ∀ y : Fin 7 → V, maxSignedSum y ≤ 1 → (normSum y = R 7 ↔ Rotated y witness)) ↔
      Restricted keep (· < benchmark) :=
  classification_iff.trans (partial_strict_iff cut)

theorem partial_gamma_iff
    (cut : ∀ k ∈ keyList, ¬ keep k → Nine.Canonical (· < R 7) k) :
    Physical.gamma = 3 / (4 + √3) ↔ Restricted keep (· ≤ benchmark) :=
  Physical.gamma_iff_value.trans (partial_value_iff cut)

theorem partial_gamma_and_unique_iff
    (cut : ∀ k ∈ keyList, ¬ keep k → Nine.Canonical (· < R 7) k) :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      Restricted keep (· < benchmark) :=
  gamma_and_unique_iff.trans (partial_strict_iff cut)

end QubitSettings.Seven.Census.Deletion.Ten
