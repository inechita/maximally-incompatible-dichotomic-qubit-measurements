import QubitMeasurements.Seven.TenBlocks
import QubitMeasurements.Seven.TenLone
import QubitMeasurements.Seven.TenOptimal
import QubitMeasurements.Seven.TenSix
import QubitMeasurements.Seven.TenWeightedAll
import QubitMeasurements.Seven.TenFour
import QubitMeasurements.Seven.TenA4More
import QubitMeasurements.Seven.TenSparse443
import QubitMeasurements.Seven.TenCapClosed
import QubitMeasurements.Seven.TenDoubled
import QubitMeasurements.Seven.TenSideClosed

/-! Remaining normalized comparisons after the rank tests, frame tests and motions.
The motion tests use optimality, so their conclusion is stated
against R 7. The reduction preserves the weak and strict endpoints separately. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Final

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
variable {x : Fin 7 → V} {S : Finset (Fin 64)}

def pending : List ℕ := Motion.pending.filter fun k =>
  decide (k ∉ Six.keysSix ∧ k ∉ Weighted.allKeys ∧ k ∉ Four.keysFour ∧
      k ∉ Paired.keysPaired ∧ k ≠ 331031314955 ∧ k ∉ Capped.keysCapped ∧
      k ∉ Doubled.keysDoubled ∧ k ∉ OneSide.keysOneSide)

theorem mem_pending (k : ℕ) :
    k ∈ pending ↔ k ∈ Motion.pending ∧
      k ∉ Six.keysSix ∧ k ∉ Weighted.allKeys ∧ k ∉ Four.keysFour ∧
      k ∉ Paired.keysPaired ∧ k ≠ 331031314955 ∧ k ∉ Capped.keysCapped ∧
      k ∉ Doubled.keysDoubled ∧ k ∉ OneSide.keysOneSide := by
  simp [pending]

theorem retained : pending.Sublist Motion.pending := List.filter_sublist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem pending_length : pending.length = 71 := by decide +kernel

theorem pending_count : pending.toFinset.card = 71 := by
  rw [List.toFinset_card_of_nodup (Motion.pending_distinct.sublist retained),pending_length]

def Goal (p : ℝ → Prop) : Prop := ∀ k ∈ pending, Nine.Canonical p k

theorem subset : pending.Sublist keyList :=
  retained.trans ((show Motion.pending.Sublist Auxiliary.remaining from
    List.filter_sublist).trans Blocks.retained)

theorem count : (keyList.toFinset \ pending.toFinset).card = 4135 := by
  have hs : pending.toFinset ⊆ keyList.toFinset :=
    fun _ h => List.mem_toFinset.mpr (subset.subset (List.mem_toFinset.mp h))
  rw [Finset.card_sdiff_of_subset hs,key_count,pending_count]

theorem cut (k : ℕ) (hk : k ∈ keyList) (hr : k ∉ pending) :
    Nine.Canonical (· < R 7) k := by
  by_cases hs : k ∈ Six.keysSix
  · exact Six.excluded hs
  by_cases hw : k ∈ Weighted.allKeys
  · exact Weighted.excluded_all hw
  by_cases hf : k ∈ Four.keysFour
  · exact Four.strict hf
  by_cases hp : k ∈ Paired.keysPaired
  · exact Paired.excluded_all hp
  by_cases hj : k = 331031314955
  · subst k
    exact Sparse.canonical443
  by_cases hcap : k ∈ Capped.keysCapped
  · exact Capped.excluded hcap
  by_cases hd : k ∈ Doubled.keysDoubled
  · exact Doubled.excluded hd
  by_cases ho : k ∈ OneSide.keysOneSide
  · exact OneSide.excluded ho
  by_cases hx : k ∈ Auxiliary.remaining
  · exact Motion.isolated_bound (by
      by_contra hn
      exact hr ((mem_pending k).mpr ⟨(Motion.mem_pending k).mpr ⟨hx,hn⟩,hs,hw,hf,hp,hj,hcap,hd,ho⟩))
  · exact fun y hc he => (Blocks.dropped hk hx y hc he).trans_le benchmark_le_R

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

end QubitSettings.Seven.Census.Deletion.Ten.Final
