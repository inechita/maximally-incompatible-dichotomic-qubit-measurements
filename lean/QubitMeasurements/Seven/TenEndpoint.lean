import QubitMeasurements.Seven.TenCover
import QubitMeasurements.Seven.TenCount
import QubitMeasurements.Seven.TenRestriction

/-!
# From all twelve-contact placements to the positive key comparisons

The traversal proves coverage of the passing chamber masks. Removing a
negative record uses the exact tied contact set of the given tuple.
No rank-three realization is inferred from acceptance. For scores at or
below the six-setting radius the known strict benchmark gap suffices.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten

open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => Fin 64
variable {p : ℝ → Prop} {x : Fin 7 → V} {S : Finset W}

theorem positive_of_listed (hc : maxSignedSum x ≤ 1) (he : Exact x S)
    (hn : S.card = 12) (hl : Listed S) : ∃ k ∈ keyList, Orbit k S := by
  obtain ⟨k,hk,σ,d,hs⟩ := hl
  have ho : Orbit k S := ⟨σ,d,hs⟩
  have ex : Exact x (mask σ d (unpack k)) := by rwa [hs]
  have ha : k ∈ Positive.accepted :=
    (Finset.mem_union.mp hk).resolve_right fun h =>
      no_rejected_orbit (List.mem_toFinset.mp h) σ d hc ex
  exact ⟨k,key_iff.mpr ⟨ha,(orbit_card ho).symm.trans hn⟩,ho⟩

/-- All twelve-contact tuples in the strict gap, including every tie. -/
theorem positive (hc : maxSignedSum x ≤ 1) (hg : R 6 < normSum x)
    (he : Exact x S) (hn : S.card = 12) : ∃ k ∈ keyList, Orbit k S :=
  positive_of_listed hc he hn (membership hc hg he hn)

theorem positive_ratio (hx : x ≠ 0) (hg : R 6 < normSum x / maxSignedSum x)
    (he : AtMax x S) (hn : S.card = 12) : ∃ k ∈ keyList, Orbit k S := by
  obtain ⟨hc,ht,hl⟩ := Thirteen.Rectangle.normalize_spec hx he
  exact positive hc (hg.trans_eq hl.symm) ht hn

theorem compare (hp : ∀ r, r ≤ R 6 → p r) (h : Remaining p)
    (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hn : S.card = 12) :
    p (normSum x) := by
  rcases le_or_gt (normSum x) (R 6) with hg|hg
  · exact hp _ hg
  obtain ⟨k,hk,σ,d,hs⟩ := positive hc hg he hn
  exact signed h hk σ d hc (by rwa [hs])

theorem compare_ratio (hp : ∀ r, r ≤ R 6 → p r) (h : Remaining p)
    (hx : x ≠ 0) (he : AtMax x S) (hn : S.card = 12) :
    p (normSum x / maxSignedSum x) := by
  obtain ⟨hc,ht,hl⟩ := Thirteen.Rectangle.normalize_spec hx he
  rw [← hl]
  exact compare hp h hc ht hn

/-- The canonical comparisons suffice for every passing chamber mask.
Here the exact tuple itself eliminates the negative part of the inventory. -/
theorem reduce (hp : ∀ r, r ≤ R 6 → p r) : Nine.Twelve p ↔ Remaining p := by
  refine ⟨from_chambers hp,?_⟩
  intro h a m _ hf hn y hc he
  obtain ⟨k,hk,σ,d,hs⟩ := positive_of_listed hc.le he hn (listed a m hf hn)
  exact signed h hk σ d hc.le (by rwa [hs])

theorem value_iff : R 7 = 4 / 3 + 1 / √3 ↔ Remaining (· ≤ benchmark) :=
  Loss.value_iff.trans (reduce fun _ h => h.trans six_lt_benchmark.le)

theorem classification_iff :
    (R 7 = 4 / 3 + 1 / √3 ∧
      ∀ y : Fin 7 → V, maxSignedSum y ≤ 1 → (normSum y = R 7 ↔ Rotated y witness)) ↔
      Remaining (· < benchmark) :=
  Loss.classification_iff.trans (reduce fun _ h => h.trans_lt six_lt_benchmark)

theorem gamma_iff : Physical.gamma = 3 / (4 + √3) ↔ Remaining (· ≤ benchmark) :=
  Loss.gamma_iff.trans (reduce fun _ h => h.trans six_lt_benchmark.le)

theorem gamma_and_unique_iff :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      Remaining (· < benchmark) :=
  Loss.gamma_and_unique_iff.trans (reduce fun _ h => h.trans_lt six_lt_benchmark)

end QubitSettings.Seven.Census.Deletion.Ten
