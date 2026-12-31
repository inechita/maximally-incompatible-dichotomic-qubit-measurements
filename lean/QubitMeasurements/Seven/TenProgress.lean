import QubitMeasurements.Seven.TenResolved
import QubitMeasurements.Seven.TenCredit
import QubitMeasurements.Seven.TenCredit964
import QubitMeasurements.Seven.TenJBand
import QubitMeasurements.Seven.TenWPilot
import QubitMeasurements.Seven.TenWGuard
import QubitMeasurements.Seven.TenWTest

/-! The twelve-contact comparison list after three strict weighted cuts.
The geometric feasibility of these masks is not needed. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Progress

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
variable {x : Fin 7 → V} {S : Finset (Fin 64)}

def pending : List ℕ := Separated.pending.filter fun k => decide (k ≠ 18833434608647 ∧ k ≠ 168231722290181 ∧ k ≠ 1125927023022615)

theorem mem_pending (k : ℕ) :
    k ∈ pending ↔ k ∈ Separated.pending ∧ k ≠ 18833434608647 ∧ k ≠ 168231722290181 ∧ k ≠ 1125927023022615 := by
  simp [pending]

theorem retained : pending.Sublist Separated.pending := List.filter_sublist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem pending_length : pending.length = 57 := by decide +kernel

theorem pending_count : pending.toFinset.card = 57 := by
  rw [List.toFinset_card_of_nodup (Motion.pending_distinct.sublist
    (retained.trans (Separated.retained.trans (Next.retained.trans (Extended.retained.trans Final.retained))))),pending_length]

def Goal (p : ℝ → Prop) : Prop := ∀ k ∈ pending, Nine.Canonical p k

theorem subset : pending.Sublist keyList := retained.trans Separated.subset

theorem count : (keyList.toFinset \ pending.toFinset).card = 4149 := by
  have hs : pending.toFinset ⊆ keyList.toFinset :=
    fun _ h => List.mem_toFinset.mpr (subset.subset (List.mem_toFinset.mp h))
  rw [Finset.card_sdiff_of_subset hs,key_count,pending_count]

theorem cut (k : ℕ) (hk : k ∈ keyList) (hr : k ∉ pending) :
    Nine.Canonical (· < R 7) k := by
  by_cases h0 : k = 18833434608647
  · subst k
    exact fun y hy he => (CreditPivot.strict964 y hy he).trans_le benchmark_le_R
  by_cases h1 : k = 168231722290181
  · subst k
    exact fun y hy he => (Weighted.strict1222 y hy he).trans_le benchmark_le_R
  by_cases h2 : k = 1125927023022615
  · subst k
    exact fun y hy he => (Weighted.strict1595 y hy he).trans_le benchmark_le_R
  exact Separated.cut k hk fun h => hr ((mem_pending k).mpr ⟨h,h0,h1,h2⟩)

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

open Displacement Displacement.Double Hexagon

/-- The two shared sufficient inequalities are separate from the exact
57-key reduction above. No premise here assumes either global endpoint. -/
def FlowCheck : Prop := ∀ a K z A b s,
  Joint.Domain a K z A b s → Joint.Certified a K z A b s

def PlaneCheck : Prop := ∀ ρ a b p q r s,
  Tail.Region ρ a b p q r s → Tail.PlanarTest ρ a b p q r s

theorem six_cut (hf : FlowCheck) (hp : PlaneCheck) (k : ℕ) (hk : k ∈ Prices.keys) :
    Nine.Canonical (· < R 7) k := by
  obtain ⟨d,hd,rfl⟩ := (Prices.mem_keys _).mp hk
  apply (exclusion_iff d).mpr
  intro y hy
  rcases hd with hd|hd
  · exact (Joint.flow_reduction hf hd hy).trans_le benchmark_le_R
  · exact (Tail.signed_reduction hp hd hy).trans_le benchmark_le_R

def other : List ℕ := pending.filter fun k => decide (k ∉ Prices.keys)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem other_count : other.toFinset.card = 51 := by
  have hs : Prices.keys.toFinset ⊆ pending.toFinset := by decide +kernel
  have he : other.toFinset = pending.toFinset \ Prices.keys.toFinset := by
    ext k
    simp [other]
  rw [he,Finset.card_sdiff_of_subset hs,pending_count,Prices.six]

theorem after_six (hf : FlowCheck) (hp : PlaneCheck)
    (k : ℕ) (hk : k ∈ keyList) (ho : k ∉ other) :
    Nine.Canonical (· < R 7) k := by
  by_cases hs : k ∈ Prices.keys
  · exact six_cut hf hp k hs
  exact cut k hk (fun h => ho (List.mem_filter.mpr ⟨h,decide_eq_true hs⟩))

theorem other_remaining {p : ℝ → Prop} :
    Restricted (· ∈ other) p ↔ ∀ k ∈ other, Nine.Canonical p k := by
  have hi : other.Sublist keyList := List.filter_sublist.trans subset
  exact restricted_iff_list (fun _ => ⟨fun h => ⟨hi.subset h,h⟩,And.right⟩)

theorem value_after_six (hf : FlowCheck) (hp : PlaneCheck) :
    R 7 = 4 / 3 + 1 / √3 ↔ ∀ k ∈ other, Nine.Canonical (· ≤ benchmark) k :=
  (partial_value_iff (keep := (· ∈ other)) (after_six hf hp)).trans other_remaining

theorem physical_after_six (hf : FlowCheck) (hp : PlaneCheck) :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      ∀ k ∈ other, Nine.Canonical (· < benchmark) k :=
  (partial_gamma_and_unique_iff (keep := (· ∈ other)) (after_six hf hp)).trans other_remaining

end QubitSettings.Seven.Census.Deletion.Ten.Progress
