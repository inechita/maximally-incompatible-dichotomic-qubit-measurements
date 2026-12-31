import QubitMeasurements.Seven.TenProgress
import QubitMeasurements.Seven.TenJAdaptive
import QubitMeasurements.Seven.TenJPrism
import QubitMeasurements.Seven.TenWPanels
import QubitMeasurements.Seven.TenMixed289
import QubitMeasurements.Seven.TenMixed593
import QubitMeasurements.Seven.TenMixed3214
import QubitMeasurements.Seven.TenMixedPlain
import QubitMeasurements.Seven.TenMixedWeighted

/-! Residual comparison list after 19 strict twelve-contact exclusions. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Advance

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
variable {x : Fin 7 → V} {S : Finset (Fin 64)}

def pending : List ℕ := Progress.pending.filter fun k => decide (k ≠ 90364184103 ∧ k ≠ 1116727280103 ∧ k ≠ 2346376042321543189 ∧ k ≠ 214865806675 ∧ k ≠ 281548058560559 ∧ k ≠ 18102359440495191 ∧ k ≠ 72127962799018459 ∧ k ≠ 74872343821881563 ∧ k ≠ 2449959442830066151 ∧ k ≠ 6926536227167409175 ∧ k ≠ 149731150987303 ∧ k ≠ 302023447303 ∧ k ≠ 72339086748233937 ∧ k ≠ 4650037370551275779 ∧ k ≠ 18155135998173927 ∧ k ≠ 1374431478747 ∧ k ≠ 35397124039425 ∧ k ≠ 18155960631632487 ∧ k ≠ 2305843019682681431)

theorem mem_pending (k : ℕ) :
    k ∈ pending ↔ k ∈ Progress.pending ∧ k ≠ 90364184103 ∧ k ≠ 1116727280103 ∧ k ≠ 2346376042321543189 ∧ k ≠ 214865806675 ∧ k ≠ 281548058560559 ∧ k ≠ 18102359440495191 ∧ k ≠ 72127962799018459 ∧ k ≠ 74872343821881563 ∧ k ≠ 2449959442830066151 ∧ k ≠ 6926536227167409175 ∧ k ≠ 149731150987303 ∧ k ≠ 302023447303 ∧ k ≠ 72339086748233937 ∧ k ≠ 4650037370551275779 ∧ k ≠ 18155135998173927 ∧ k ≠ 1374431478747 ∧ k ≠ 35397124039425 ∧ k ≠ 18155960631632487 ∧ k ≠ 2305843019682681431 := by
  simp [pending]

theorem retained : pending.Sublist Progress.pending := List.filter_sublist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem pending_length : pending.length = 38 := by decide +kernel

theorem pending_count : pending.toFinset.card = 38 := by
  rw [List.toFinset_card_of_nodup (Motion.pending_distinct.sublist
    (retained.trans (Progress.retained.trans (Separated.retained.trans (Next.retained.trans (Extended.retained.trans Final.retained)))))),pending_length]

def Goal (p : ℝ → Prop) : Prop := ∀ k ∈ pending, Nine.Canonical p k

theorem subset : pending.Sublist keyList := retained.trans Progress.subset

theorem count : (keyList.toFinset \ pending.toFinset).card = 4168 := by
  have hs : pending.toFinset ⊆ keyList.toFinset :=
    fun _ h => List.mem_toFinset.mpr (subset.subset (List.mem_toFinset.mp h))
  rw [Finset.card_sdiff_of_subset hs,key_count,pending_count]

theorem cut (k : ℕ) (hk : k ∈ keyList) (hr : k ∉ pending) :
    Nine.Canonical (· < R 7) k := by
  by_cases h0 : k = 90364184103
  · subst k
    exact fun y hy he => (Mixed.strict289 y hy he).trans_le benchmark_le_R
  by_cases h1 : k = 1116727280103
  · subst k
    exact fun y hy he => (Mixed.strict593 y hy he).trans_le benchmark_le_R
  by_cases h2 : k = 2346376042321543189
  · subst k
    exact fun y hy he => (Mixed.strict3214 y hy he).trans_le benchmark_le_R
  by_cases h3 : k = 214865806675
  · subst k
    exact fun y hy he => (Mixed.strict384 y hy he).trans_le benchmark_le_R
  by_cases h4 : k = 281548058560559
  · subst k
    exact fun y hy he => (Mixed.strict1369 y hy he).trans_le benchmark_le_R
  by_cases h5 : k = 18102359440495191
  · subst k
    exact fun y hy he => (Mixed.strict2009 y hy he).trans_le benchmark_le_R
  by_cases h6 : k = 72127962799018459
  · subst k
    exact fun y hy he => (Mixed.strict2384 y hy he).trans_le benchmark_le_R
  by_cases h7 : k = 74872343821881563
  · subst k
    exact fun y hy he => (Mixed.strict2416 y hy he).trans_le benchmark_le_R
  by_cases h8 : k = 2449959442830066151
  · subst k
    exact fun y hy he => (Mixed.strict3240 y hy he).trans_le benchmark_le_R
  by_cases h9 : k = 6926536227167409175
  · subst k
    exact fun y hy he => (Mixed.strict3757 y hy he).trans_le benchmark_le_R
  by_cases h10 : k = 149731150987303
  · subst k
    exact fun y hy he => (Mixed.strict1193 y hy he).trans_le benchmark_le_R
  by_cases h11 : k = 302023447303
  · subst k
    exact fun y hy he => (Mixed.strict433 y hy he).trans_le benchmark_le_R
  by_cases h12 : k = 72339086748233937
  · subst k
    exact fun y hy he => (Mixed.strict2393 y hy he).trans_le benchmark_le_R
  by_cases h13 : k = 4650037370551275779
  · subst k
    exact fun y hy he => (Mixed.strict3524 y hy he).trans_le benchmark_le_R
  by_cases h14 : k = 18155135998173927
  · subst k
    exact fun y hy he => (Mixed.strict2011 y hy he).trans_le benchmark_le_R
  by_cases h15 : k = 1374431478747
  · subst k
    exact fun y hy he => (Mixed.strict649 y hy he).trans_le benchmark_le_R
  by_cases h16 : k = 35397124039425
  · subst k
    exact fun y hy he => (Mixed.strict999 y hy he).trans_le benchmark_le_R
  by_cases h17 : k = 18155960631632487
  · subst k
    exact fun y hy he => (Mixed.strict2020 y hy he).trans_le benchmark_le_R
  by_cases h18 : k = 2305843019682681431
  · subst k
    exact fun y hy he => (Mixed.strict3049 y hy he).trans_le benchmark_le_R
  exact Progress.cut k hk fun h => hr ((mem_pending k).mpr ⟨h,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩)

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

def FlowCheck : Prop := ∀ a K z A b s,
  Joint.Domain a K z A b s → Joint.Moment a A b →
  ¬ Joint.Prism.patch.Inside A b s → Joint.Adaptive a K z A b s

theorem flow_residual (hf : FlowCheck) {d : Site} {y : Fin 7 → V}
    (hd : d ∈ flowSites) (hy : Model d y) : normSum y < benchmark := by
  by_contra! hl
  obtain ⟨e,he⟩ := flow_chart hd hy hl
  by_cases hb : Joint.Prism.patch.Inside e.marked.α e.marked.β (e.marked.β*e.ξ)
  · exact hl.not_gt (Joint.Prism.patch_strict e he.1 hb)
  exact hl.not_gt (Joint.Adaptive.sound e he.1
    (hf _ _ _ _ _ _ (Joint.domain e he.1 hl) (Joint.flow_moment e he.1 hl) hb))

def PlaneCheck : Prop := (Tail.Polar.Trimmed)

theorem six_cut (hf : FlowCheck) (hp : PlaneCheck) (k : ℕ) (hk : k ∈ Prices.keys) :
    Nine.Canonical (· < R 7) k := by
  obtain ⟨d,hd,rfl⟩ := (Prices.mem_keys _).mp hk
  apply (exclusion_iff d).mpr
  intro y hy
  rcases hd with hd|hd
  · exact (flow_residual hf hd hy).trans_le benchmark_le_R
  · exact (Tail.Polar.trimmed_reduction hp hd hy).trans_le benchmark_le_R

def other : List ℕ := pending.filter fun k => decide (k ∉ Prices.keys)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem other_count : other.toFinset.card = 32 := by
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

end QubitSettings.Seven.Census.Deletion.Ten.Advance
