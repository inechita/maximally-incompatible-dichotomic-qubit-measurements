import QubitMeasurements.Seven.TenMorePaid
import QubitMeasurements.Seven.TenPaid
import QubitMeasurements.Seven.TenRestriction
import QubitMeasurements.Seven.TenInventory

/-! The two streams are checked against the original ledger in order.
Zero codes defer exactly the specified sublist. All other codes give a
bound at the six-setting value. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Blocks

open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {k : ℕ} {x : Fin 7 → V}

/-- The 4,027 disjoint-block tests are a score test. The tuple is
allowed to have zero columns at or below the six-setting score. -/
theorem cap (hk : k ∈ keyList) (hr : k ∉ Auxiliary.remaining) :
    Nine.Canonical (· ≤ R 6) k := by
  intro y hc he
  by_cases h : k ∈ Book.remaining
  · obtain ⟨w,hw⟩ := Auxiliary.obtain_check h hr
    exact Obtuse.More.test_sound hw hc he
  · obtain ⟨w,hw⟩ := Book.obtain_check hk h
    exact Obtuse.le_six hw hc fun t ht => (he t).mpr ht

theorem dropped (hk : k ∈ keyList) (hr : k ∉ Auxiliary.remaining) :
    Nine.Canonical (· < benchmark) k :=
  fun y hc he => (cap hk hr y hc he).trans_lt six_lt_benchmark

theorem signed_cap (hk : k ∈ keyList) (hr : k ∉ Auxiliary.remaining)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (hc : maxSignedSum x ≤ 1)
    (he : Exact x (mask σ d (unpack k))) : normSum x ≤ R 6 :=
  Nine.signed (cap hk hr) σ d hc he

theorem ratio_cap (hk : k ∈ keyList) (hr : k ∉ Auxiliary.remaining)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (hx : x ≠ 0)
    (he : AtMax x (mask σ d (unpack k))) : normSum x / maxSignedSum x ≤ R 6 :=
  Nine.signed_ratio (cap hk hr) σ d hx he

theorem retained : Auxiliary.remaining.Sublist keyList := Auxiliary.subset.trans Book.subset

theorem checked_count : (keyList.toFinset \ Auxiliary.remaining.toFinset).card = 4027 := by
  have hs : Auxiliary.remaining.toFinset ⊆ keyList.toFinset :=
    fun _ h => List.mem_toFinset.mpr (retained.subset (List.mem_toFinset.mp h))
  rw [Finset.card_sdiff_of_subset hs,key_count,Auxiliary.remaining_count]

theorem reduce {p : ℝ → Prop} (hp : ∀ s, s < benchmark → p s) :
    Remaining p ↔ ∀ k ∈ Auxiliary.remaining, Nine.Canonical p k := by
  refine ⟨fun h k hk => h k (retained.subset hk), ?_⟩
  intro h k hk
  by_cases hr : k ∈ Auxiliary.remaining
  · exact h k hr
  · exact fun y hc he => hp _ (dropped hk hr y hc he)

end QubitSettings.Seven.Census.Deletion.Ten.Blocks
