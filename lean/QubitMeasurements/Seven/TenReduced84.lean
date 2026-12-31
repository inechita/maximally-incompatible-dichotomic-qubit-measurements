import QubitMeasurements.Seven.TenJoint279
import QubitMeasurements.Seven.TenPairExtra173
import QubitMeasurements.Seven.TenPairExtra544
import QubitMeasurements.Seven.TenQuintClose
import QubitMeasurements.Seven.TenJoint58AltComplete
import QubitMeasurements.Seven.TenJoint152Complete
import QubitMeasurements.Seven.TenJoint153Complete
import QubitMeasurements.Seven.TenJoint162Complete
import QubitMeasurements.Seven.TenJoint172Complete
import QubitMeasurements.Seven.TenJoint176Complete
import QubitMeasurements.Seven.TenJoint279AltComplete
import QubitMeasurements.Seven.TenJoint513SixComplete
import QubitMeasurements.Seven.TenJoint534Complete
import QubitMeasurements.Seven.TenJoint630Complete
import QubitMeasurements.Seven.TenJoint720Complete
import QubitMeasurements.Seven.TenJoint731Complete
import QubitMeasurements.Seven.TenJoint864Complete
import QubitMeasurements.Seven.TenJoint903Complete
import QubitMeasurements.Seven.TenJoint944AltComplete
import QubitMeasurements.Seven.TenJoint1400Complete
import QubitMeasurements.Seven.TenJoint1529AltComplete
import QubitMeasurements.Seven.TenJoint1544AltComplete
import QubitMeasurements.Seven.TenJoint1640Complete
import QubitMeasurements.Seven.TenJoint1688Complete
import QubitMeasurements.Seven.TenJoint1947AltComplete
import QubitMeasurements.Seven.TenJoint2143Complete
import QubitMeasurements.Seven.TenJoint2745Complete
import QubitMeasurements.Seven.TenJoint2926Complete
import QubitMeasurements.Seven.TenJoint3022Complete
import QubitMeasurements.Seven.TenJoint3602Complete
import QubitMeasurements.Seven.TenJoint3826Complete

/-! Exact strict comparisons on the reduced twelve-contact list. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Reduced84

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
variable {x : Fin 7 → V} {S : Finset (Fin 64)}

set_option maxRecDepth 16384 in
def pending : List ℕ := Reduced83.pending.filter fun k => decide (k ≠ 12889399527 ∧
    k ≠ 27111994663 ∧
    k ≠ 27113300023 ∧
    k ≠ 27382534199 ∧
    k ≠ 27648864551 ∧
    k ≠ 27648865543 ∧
    k ≠ 27682410823 ∧
    k ≠ 85933437471 ∧
    k ≠ 687211872999 ∧
    k ≠ 893370630555 ∧
    k ≠ 992221332229 ∧
    k ≠ 1241321571375 ∧
    k ≠ 2336469878531 ∧
    k ≠ 2748796109799 ∧
    k ≠ 8811129636955 ∧
    k ≠ 13194140920359 ∧
    k ≠ 17729625920567 ∧
    k ≠ 283674000335079 ∧
    k ≠ 565148979971411 ∧
    k ≠ 598134325997621 ∧
    k ≠ 1139111227361831 ∧
    k ≠ 1688875630081319 ∧
    k ≠ 4503617345234991 ∧
    k ≠ 9572348234565459 ∧
    k ≠ 36029639369425831 ∧
    k ≠ 36099715519091163 ∧
    k ≠ 577023712055525463 ∧
    k ≠ 865113946510590129 ∧
    k ≠ 1202461169235788091 ∧
    k ≠ 5188159991713890391 ∧
    k ≠ 7421932185923486983)

theorem retained : pending.Sublist Reduced83.pending := List.filter_sublist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem pending_length : pending.length = 0 := by decide +kernel

theorem pending_count : pending.toFinset.card = 0 := by
  rw [List.toFinset_card_of_nodup (Motion.pending_distinct.sublist
    (retained.trans (Reduced83.retained.trans (((Milestone83.retained.trans Advance.retained).trans Progress.retained).trans (Separated.retained.trans (Next.retained.trans (Extended.retained.trans Final.retained))))))),pending_length]

def Goal (p : ℝ → Prop) : Prop := ∀ k ∈ pending, Nine.Canonical p k

theorem subset : pending.Sublist keyList := retained.trans Reduced83.subset

theorem count : (keyList.toFinset \ pending.toFinset).card = 4206 := by
  have hs : pending.toFinset ⊆ keyList.toFinset :=
    fun _ h => List.mem_toFinset.mpr (subset.subset (List.mem_toFinset.mp h))
  rw [Finset.card_sdiff_of_subset hs,key_count,pending_count]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem cut (k : ℕ) (hk : k ∈ keyList) (hr : k ∉ pending) :
    Nine.Canonical (· < R 7) k := by
  by_cases h58 : k = 12889399527
  · subst k
    exact fun y hy he => (Joint58Alt.strict58 y hy he).trans_le benchmark_le_R
  by_cases h152 : k = 27111994663
  · subst k
    exact fun y hy he => (Joint152.strict152 y hy he).trans_le benchmark_le_R
  by_cases h153 : k = 27113300023
  · subst k
    exact fun y hy he => (Joint153.strict153 y hy he).trans_le benchmark_le_R
  by_cases h162 : k = 27382534199
  · subst k
    exact fun y hy he => (Joint162.strict162 y hy he).trans_le benchmark_le_R
  by_cases h172 : k = 27648864551
  · subst k
    exact fun y hy he => (Joint172.strict172 y hy he).trans_le benchmark_le_R
  by_cases h173 : k = 27648865543
  · subst k
    exact Paired.bound173
  by_cases h176 : k = 27682410823
  · subst k
    exact fun y hy he => (Joint176.strict176 y hy he).trans_le benchmark_le_R
  by_cases h279 : k = 85933437471
  · subst k
    exact fun y hy he => (Joint279Alt.strict279 y hy he).trans_le benchmark_le_R
  by_cases h513 : k = 687211872999
  · subst k
    exact fun y hy he => (Joint513Six.strict513 y hy he).trans_le benchmark_le_R
  by_cases h534 : k = 893370630555
  · subst k
    exact fun y hy he => (Joint534.strict534 y hy he).trans_le benchmark_le_R
  by_cases h544 : k = 992221332229
  · subst k
    exact Paired.bound544
  by_cases h630 : k = 1241321571375
  · subst k
    exact fun y hy he => (Joint630.strict630 y hy he).trans_le benchmark_le_R
  by_cases h720 : k = 2336469878531
  · subst k
    exact fun y hy he => (Joint720.strict720 y hy he).trans_le benchmark_le_R
  by_cases h731 : k = 2748796109799
  · subst k
    exact fun y hy he => (Joint731.strict731 y hy he).trans_le benchmark_le_R
  by_cases h864 : k = 8811129636955
  · subst k
    exact fun y hy he => (Joint864.strict864 y hy he).trans_le benchmark_le_R
  by_cases h903 : k = 13194140920359
  · subst k
    exact fun y hy he => (Joint903.strict903 y hy he).trans_le benchmark_le_R
  by_cases h944 : k = 17729625920567
  · subst k
    exact fun y hy he => (Joint944Alt.strict944 y hy he).trans_le benchmark_le_R
  by_cases h1400 : k = 283674000335079
  · subst k
    exact fun y hy he => (Joint1400.strict1400 y hy he).trans_le benchmark_le_R
  by_cases h1529 : k = 565148979971411
  · subst k
    exact fun y hy he => (Joint1529Alt.strict1529 y hy he).trans_le benchmark_le_R
  by_cases h1544 : k = 598134325997621
  · subst k
    exact fun y hy he => (Joint1544Alt.strict1544 y hy he).trans_le benchmark_le_R
  by_cases h1640 : k = 1139111227361831
  · subst k
    exact fun y hy he => (Joint1640.strict1640 y hy he).trans_le benchmark_le_R
  by_cases h1688 : k = 1688875630081319
  · subst k
    exact fun y hy he => (Joint1688.strict1688 y hy he).trans_le benchmark_le_R
  by_cases h1794 : k = 4503617345234991
  · subst k
    exact (Quint.strict (d:=Displacement.site1794) (Or.inl rfl))
  by_cases h1947 : k = 9572348234565459
  · subst k
    exact fun y hy he => (Joint1947Alt.strict1947 y hy he).trans_le benchmark_le_R
  by_cases h2143 : k = 36029639369425831
  · subst k
    exact fun y hy he => (Joint2143.strict2143 y hy he).trans_le benchmark_le_R
  by_cases h2170 : k = 36099715519091163
  · subst k
    exact (Quint.strict (d:=Displacement.site2170) (Or.inr rfl))
  by_cases h2745 : k = 577023712055525463
  · subst k
    exact fun y hy he => (Joint2745.strict2745 y hy he).trans_le benchmark_le_R
  by_cases h2926 : k = 865113946510590129
  · subst k
    exact fun y hy he => (Joint2926.strict2926 y hy he).trans_le benchmark_le_R
  by_cases h3022 : k = 1202461169235788091
  · subst k
    exact fun y hy he => (Joint3022.strict3022 y hy he).trans_le benchmark_le_R
  by_cases h3602 : k = 5188159991713890391
  · subst k
    exact fun y hy he => (Joint3602.strict3602 y hy he).trans_le benchmark_le_R
  by_cases h3826 : k = 7421932185923486983
  · subst k
    exact fun y hy he => (Joint3826.strict3826 y hy he).trans_le benchmark_le_R
  exact Reduced83.cut k hk fun h => hr (List.mem_filter.mpr ⟨h,decide_eq_true ⟨h58,h152,h153,h162,h172,h173,h176,h279,h513,h534,h544,h630,h720,h731,h864,h903,h944,h1400,h1529,h1544,h1640,h1688,h1794,h1947,h2143,h2170,h2745,h2926,h3022,h3602,h3826⟩⟩)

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

end QubitSettings.Seven.Census.Deletion.Ten.Reduced84

/-! The ten-deletion enumeration has no remaining orbit.
The exclusions compare against the vector optimum itself. On the two
angular masks, this is all that is needed before its exact value is known. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Reduced84

theorem no_keys : pending = [] :=
  List.length_eq_zero_iff.mp pending_length

theorem all_strict : Goal (· < benchmark) := by
  intro k hk
  simp [no_keys] at hk

end QubitSettings.Seven.Census.Deletion.Ten.Reduced84

namespace QubitSettings.Seven

open Census.Deletion.Ten.Reduced84 (all_strict)

/-- The extremal value and the full orbit of capped vector maximizers. -/
theorem vector_value_and_unique :
    R 7 = 4 / 3 + 1 / √3 ∧
      ∀ y : Fin 7 → EuclideanSpace ℝ (Fin 3), maxSignedSum y ≤ 1 →
        (normSum y = R 7 ↔ Rotated y witness) :=
  Census.Deletion.Ten.Reduced84.classification_iff.mpr all_strict

theorem R_seven : R 7 = 4 / 3 + 1 / √3 :=
  vector_value_and_unique.1


/-- Every exact twelve-contact tuple is strictly below the final value. -/
theorem twelve_strict {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} {S : Finset (Fin 64)}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x S) (hs : S.card = 12) :
    normSum x < 4 / 3 + 1 / √3 := by
  rw [← R_seven]
  rcases Census.Deletion.Ten.Reduced84.score hc he hs with h | ⟨k,hk,_⟩
  · exact h
  · simp [Census.Deletion.Ten.Reduced84.no_keys] at hk

theorem twelve_strict_ratio {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} {S : Finset (Fin 64)}
    (hx : x ≠ 0) (he : Census.Thirteen.SixContacts.AtMax x S) (hs : S.card = 12) :
    normSum x / maxSignedSum x < 4 / 3 + 1 / √3 := by
  rw [← R_seven]
  rcases Census.Deletion.Ten.Reduced84.ratio hx he hs with h | ⟨k,hk,_⟩
  · exact h
  · simp [Census.Deletion.Ten.Reduced84.no_keys] at hk

namespace Physical

/-- Maley, Theorem 1.1. All seven binary effects on the qubit are allowed.
The sharp configurations are obtained by a proper rotation of the three axes
and four diagonal lines, with arbitrary relabeling and independent outcome swaps. -/
theorem threshold_and_unique :
    gamma = 3 / (4 + √3) ∧
      ∀ E : Effects, Valid E → (visibility E = gamma ↔ CubeLines E) :=
  Census.Deletion.Ten.Reduced84.gamma_and_unique_iff.mpr all_strict

theorem gamma_seven : gamma = 3 / (4 + √3) := threshold_and_unique.1

theorem optimal_effects (E : Effects) (h : Valid E) :
    visibility E = 3 / (4 + √3) ↔ CubeLines E := by
  simpa only [gamma_seven] using threshold_and_unique.2 E h

end Physical
end QubitSettings.Seven
