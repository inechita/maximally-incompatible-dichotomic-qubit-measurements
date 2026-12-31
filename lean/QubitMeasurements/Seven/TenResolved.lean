import QubitMeasurements.Seven.TenPriceGate
import QubitMeasurements.Seven.TenSeparated

/-! Split the checked twelve-contact census at the six A9 price tests.
For the value, only a selected maximizer needs to satisfy the pricing
conditions. The strict direction still covers every maximizer. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Prices

open Displacement Hexagon
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2800000

def keys : List ℕ := flowKeys ++ [site1794.key,site2170.key]

theorem mem_keys (k : ℕ) : k ∈ keys ↔ Covered k := by
  rw [keys,List.mem_append,flowKeys,List.mem_map]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (⟨d,h,rfl⟩|rfl|rfl)
    · exact ⟨d,.inl h,rfl⟩
    · exact ⟨site1794,.inr (.inl rfl),rfl⟩
    · exact ⟨site2170,.inr (.inr rfl),rfl⟩
  · rintro ⟨d,h,rfl⟩
    rcases h with h|rfl|rfl
    · exact .inl ⟨d,h,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem six : keys.toFinset.card = 6 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
theorem subset : keys.toFinset ⊆ Separated.pending.toFinset := by decide +kernel

theorem other_count : (Separated.pending.toFinset \ keys.toFinset).card = 54 := by
  rw [Finset.card_sdiff_of_subset subset,Separated.pending_count,six]

def Compare (strict : Bool) (x y : ℝ) := if strict then x < y else x ≤ y

def Checks (strict : Bool) : Prop :=
  (∀ k ∈ Separated.pending, ¬ Covered k → Nine.Canonical (fun l => Compare strict l benchmark) k) ∧
  ∀ d, Selected d → ∀ y, Model d y → benchmark ≤ normSum y →
    ∀ f, Input d y f → Compare strict 0 (f benchmark)

theorem checks_iff (strict : Bool) :
    Separated.Goal (fun l => Compare strict l benchmark) ↔ Checks strict := by
  constructor
  · intro h
    refine ⟨fun k hk _ => h k hk,?_⟩
    intro d hd y hy _ f hf
    have hk := List.mem_toFinset.mp (subset (List.mem_toFinset.mpr
      ((mem_keys d.key).mpr ⟨d,hd,rfl⟩)))
    have hh : Compare strict (normSum y) benchmark := by
      obtain ⟨x,rfl⟩ := Transport.switch_surjective d.place.σ d.place.d y
      have ht := Transport.switch_related d.place.σ d.place.d x
      have he := (Transport.exact_switch_iff d.place.σ d.place.d x d.S).mp hy.2.1
      rw [d.binding] at he
      rw [ht.length]
      exact h d.key hk x (ht.cap.symm.trans_le hy.1) he
    have hs := signs hy hf (le_refl benchmark)
    cases strict
    · exact hs.2.2.mpr hh
    · exact hs.1.mpr hh
  · intro h
    have hv : R 7 = benchmark := by
      rcases selected_alternative with hv|⟨hg,k,hk,y,hc,hl,he⟩
      · exact hv
      by_cases hu : k ∈ Separated.pending
      · by_cases hu' : Covered k
        · obtain ⟨d,hd,rfl⟩ := hu'
          have hy := transport d hc.le he hl
          have hz := (Transport.switch_related d.place.σ d.place.d y).length.trans hl
          have hb := hg.trans_eq hz.symm
          obtain ⟨f,hf⟩ := inputs hd hy hb.le
          have ht := h.2 d hd _ hy hb.le f hf
          have hs := signs hy hf (le_refl benchmark)
          cases strict
          · exact (hb.not_ge (hs.2.2.mp ht)).elim
          · exact (hb.not_ge (hs.1.mp ht).le).elim
        · have ht := h.1 k hu hu' y hc.le he
          cases strict
          · exact (hg.not_ge (hl.symm.trans_le ht)).elim
          · exact (hg.not_ge (hl.symm.trans_le (le_of_lt ht))).elim
      · exact ((Separated.cut k hk hu y hc.le he).ne hl).elim
    intro k hk
    by_cases hu : Covered k
    · obtain ⟨d,hd,rfl⟩ := hu
      cases strict
      · intro y hc _
        exact ((isGreatest_R 7).2 ⟨y,hc,rfl⟩ : normSum y ≤ R 7).trans_eq hv
      · have e := (exclusion hd).mpr (by
          intro y hy hb f hf
          rw [hv]
          exact h.2 d hd y hy hb f hf)
        intro y hc he
        exact (e y hc he).trans_eq hv
    · exact h.1 k hk hu

theorem value_iff : R 7 = 4 / 3 + 1 / √3 ↔ Checks false :=
  Separated.value_iff.trans (checks_iff false)

theorem classification_iff :
    (R 7 = 4 / 3 + 1 / √3 ∧
      ∀ y : Fin 7 → V, maxSignedSum y ≤ 1 → (normSum y = R 7 ↔ Rotated y witness)) ↔
      Checks true :=
  Separated.classification_iff.trans (checks_iff true)

theorem gamma_iff : Physical.gamma = 3 / (4 + √3) ↔ Checks false :=
  Separated.gamma_iff.trans (checks_iff false)

theorem gamma_and_unique_iff :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      Checks true :=
  Separated.gamma_and_unique_iff.trans (checks_iff true)

end QubitSettings.Seven.Census.Deletion.Ten.Prices
