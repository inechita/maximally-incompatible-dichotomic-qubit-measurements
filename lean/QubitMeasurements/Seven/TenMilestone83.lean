import QubitMeasurements.Seven.TenPaidTrial
import QubitMeasurements.Seven.TenMilestone82
import QubitMeasurements.Seven.TenJCloseComplete0
import QubitMeasurements.Seven.TenEnd837Complete0
import QubitMeasurements.Seven.TenWSupportTensor
import QubitMeasurements.Seven.TenTableFull

/-! Exact strict comparisons on the reduced twelve-contact list. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Milestone83

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
variable {x : Fin 7 → V} {S : Finset (Fin 64)}

open Displacement Displacement.Double Hexagon

theorem all_flow {d : Site} (hd : d ∈ flowSites) :
    Nine.Canonical (· < R 7) d.key := by
  apply (exclusion_iff d).mpr
  intro y hy
  exact (Milestone82.flow Tensor.Traversal.certified hd hy).trans_le benchmark_le_R

def pending : List ℕ := Advance.pending.filter fun k =>
  decide (k ≠ 687212596539 ∧
    k ≠ 281483567815427 ∧
    k ≠ 72626050139423975 ∧
    k ≠ 144680337053650503 ∧
    k ≠ 5570710799361 ∧
    k ≠ 1157442696424723229)

theorem retained : pending.Sublist Advance.pending := List.filter_sublist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem pending_length : pending.length = 32 := by decide +kernel

theorem pending_count : pending.toFinset.card = 32 := by
  rw [List.toFinset_card_of_nodup (Motion.pending_distinct.sublist
    (retained.trans ((Advance.retained.trans Progress.retained).trans (Separated.retained.trans (Next.retained.trans (Extended.retained.trans Final.retained)))))),pending_length]

def Goal (p : ℝ → Prop) : Prop := ∀ k ∈ pending, Nine.Canonical p k

theorem subset : pending.Sublist keyList := retained.trans Advance.subset

theorem count : (keyList.toFinset \ pending.toFinset).card = 4174 := by
  have hs : pending.toFinset ⊆ keyList.toFinset :=
    fun _ h => List.mem_toFinset.mpr (subset.subset (List.mem_toFinset.mp h))
  rw [Finset.card_sdiff_of_subset hs,key_count,pending_count]

theorem cut (k : ℕ) (hk : k ∈ keyList) (hr : k ∉ pending) :
    Nine.Canonical (· < R 7) k := by
  by_cases h515 : k = 687212596539
  · subst k
    exact all_flow (d:=site515) (by simp [flowSites])
  by_cases h1324 : k = 281483567815427
  · subst k
    exact all_flow (d:=site1324) (by simp [flowSites])
  by_cases h2403 : k = 72626050139423975
  · subst k
    exact all_flow (d:=site2403) (by simp [flowSites])
  by_cases h2473 : k = 144680337053650503
  · subst k
    exact all_flow (d:=site2473) (by simp [flowSites])
  by_cases h837 : k = 5570710799361
  · subst k
    exact fun y hy he => (Joint837.Case3_2.strict837 y hy he).trans_le benchmark_le_R
  by_cases h3011 : k = 1157442696424723229
  · subst k
    exact fun y hy he => (Joint3011.LastBranch.strict3011 y hy he).trans_le benchmark_le_R
  exact Advance.cut k hk fun h => hr (List.mem_filter.mpr ⟨h,
    decide_eq_true ⟨h515,h1324,h2403,h2473,h837,h3011⟩⟩)

theorem signed (k : ℕ) (hk : k ∈ keyList) (hr : k ∉ pending)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (hc : maxSignedSum x ≤ 1)
    (he : Exact x (mask σ d (unpack k))) : normSum x < R 7 :=
  Nine.signed (cut k hk hr) σ d hc he

theorem signed_ratio (k : ℕ) (hk : k ∈ keyList) (hr : k ∉ pending)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (hx : x ≠ 0)
    (he : AtMax x (mask σ d (unpack k))) : normSum x / maxSignedSum x < R 7 :=
  Nine.signed_ratio (cut k hk hr) σ d hx he

theorem optimizer (hc : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (he : Exact x S) (hn : S.card = 12) :
    ∃ k ∈ pending, Orbit k S := by
  obtain ⟨k,hk,σ,d,hs⟩ := positive hc (deletion_gap.trans_eq hl.symm) he hn
  refine ⟨k,?_,σ,d,hs⟩
  by_contra h
  rw [← hs] at he
  exact (Nine.signed (cut k hk h) σ d hc he).ne hl

theorem score (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hn : S.card = 12) :
    normSum x < R 7 ∨ ∃ k ∈ pending, Orbit k S := by
  rcases lt_or_eq_of_le ((isGreatest_R 7).2 ⟨x,hc,rfl⟩ : normSum x ≤ R 7) with h|h
  · exact .inl h
  · exact .inr (optimizer hc h he hn)

theorem ratio (hx : x ≠ 0) (he : AtMax x S) (hn : S.card = 12) :
    normSum x / maxSignedSum x < R 7 ∨ ∃ k ∈ pending, Orbit k S := by
  obtain ⟨hc,ht,hl⟩ := Thirteen.Rectangle.normalize_spec hx he
  rw [← hl]
  exact score hc ht hn

theorem remaining {p : ℝ → Prop} :
    Restricted (· ∈ pending) p ↔ Goal p :=
  restricted_iff_list (fun _ => ⟨fun h => ⟨subset.subset h,h⟩,And.right⟩)

theorem value_iff : R 7 = 4 / 3 + 1 / √3 ↔ Goal (· ≤ benchmark) :=
  (partial_value_iff (keep := (· ∈ pending)) cut).trans remaining

theorem classification_iff :
    (R 7 = 4 / 3 + 1 / √3 ∧
      ∀ y : Fin 7 → V, maxSignedSum y ≤ 1 → (normSum y = R 7 ↔ Rotated y witness)) ↔
      Goal (· < benchmark) :=
  (partial_classification_iff (keep := (· ∈ pending)) cut).trans remaining

theorem gamma_iff : Physical.gamma = 3 / (4 + √3) ↔ Goal (· ≤ benchmark) :=
  (partial_gamma_iff (keep := (· ∈ pending)) cut).trans remaining

theorem gamma_and_unique_iff :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      Goal (· < benchmark) :=
  (partial_gamma_and_unique_iff (keep := (· ∈ pending)) cut).trans remaining

end QubitSettings.Seven.Census.Deletion.Ten.Milestone83
