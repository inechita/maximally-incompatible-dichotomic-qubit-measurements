import QubitMeasurements.Seven.TenComparison

/-!
# Restrict the ledger after certified comparisons

The mask of each removed key must be handled for every capped tuple.
Retained keys can be given by a predicate, an ordered sublist or their
original chamber and deletion coordinates.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten

variable {keep : ℕ → Prop} {p : ℝ → Prop}

/-- Only the comparison on the retained part of the positive ledger. -/
def Restricted (keep : ℕ → Prop) (p : ℝ → Prop) : Prop :=
  ∀ k ∈ keyList, keep k → Nine.Canonical p k

theorem restrict (hp : ∀ r, r < benchmark → p r)
    (cut : ∀ k ∈ keyList, ¬ keep k → Nine.Canonical (· < benchmark) k) :
    Remaining p ↔ Restricted keep p := by
  refine ⟨fun h k hk _ => h k hk, ?_⟩
  intro h k hk
  by_cases hu : keep k
  · exact h k hk hu
  exact fun y hc he => hp _ (cut k hk hu y hc he)

/-- A list equality is checked logically. Omitting a kept key would
invalidate the reverse implication. -/
theorem restricted_iff_list {ks : List ℕ} (hs : ∀ k, k ∈ ks ↔ k ∈ keyList ∧ keep k) :
    Restricted keep p ↔ ∀ k ∈ ks, Nine.Canonical p k := by
  constructor
  · intro h k hk
    obtain ⟨ha,hb⟩ := (hs k).mp hk
    exact h k ha hb
  · exact fun h k ha hb => h k ((hs k).mpr ⟨ha,hb⟩)

theorem restricted_iff_native :
    Restricted keep p ↔ ∀ t ∈ ledger, keep t.1 → Native p t.2.1 t.2.2 := by
  constructor
  · rintro h ⟨k,a,m⟩ ht hu
    exact (canonical_iff_native ht).mp
      (h k (List.mem_map.mpr ⟨(k,a,m),ht,rfl⟩) hu)
  · intro h k hk hu
    obtain ⟨⟨k',a,m⟩,ht,rfl⟩ := List.mem_map.mp hk
    exact (canonical_iff_native (p := p) ht).mpr (h (k',a,m) ht hu)

/-- Finite exclusions may also compare directly against the optimum.
The retained part needs only strict suboptimality in that formulation. -/
theorem optimizer_split
    (cut : ∀ k ∈ keyList, ¬ keep k → Nine.Canonical (· < R 7) k) :
    Remaining (· < R 7) ↔ Restricted keep (· < R 7) := by
  refine ⟨fun h k hk _ => h k hk, ?_⟩
  intro h k hk
  by_cases hu : keep k
  · exact h k hk hu
  · exact cut k hk hu

end QubitSettings.Seven.Census.Deletion.Ten
