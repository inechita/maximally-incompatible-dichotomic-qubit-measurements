import QubitMeasurements.Seven.ConeCoverage

/-!
# The twelve-contact part of the positive inventory

Retain the original chamber and deletion mask as well as the orbit key.
The index is in the checked order of the full positive list. An entry
certifies the strict linear test only. The rank-three score is separate.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten

open Interpolation (retained)

/-- Exact ten-deletion records projected to their native addresses. -/
def ledger : List (ℕ × Fin 11 × ℕ) :=
  (Positive.list5934.filter (fun e => decide (e.omitted.card = 10))).map Cone.High.triple

def keyList : List ℕ := ledger.map Prod.fst

theorem distinct : keyList.Nodup := by
  have hn : (Positive.list5934.map Positive.Record.key).Nodup :=
    (List.isChain_iff_pairwise.mp Positive.valid5934.2.2.1).imp (fun {_ _} h => ne_of_lt h)
  rw [keyList, ledger, List.map_map]
  exact hn.sublist (List.filter_sublist.map Positive.Record.key)

/-- The signed placement sends the complete retained set onto the key.
The ten deleted positions count chamber samples, not arbitrary sign words. -/
theorem address {k m : ℕ} {a : Fin 11} (h : (k,a,m) ∈ ledger) :
    k ∈ Positive.accepted ∧ (retained a m).card = 12 ∧
      ∃ σ d, Transport.mask σ d (retained a m) = unpack k := by
  obtain ⟨e,he,eq⟩ := List.mem_map.mp h
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp he
  have hd : e.omitted.card = 10 := of_decide_eq_true h₂
  simp only [Cone.High.triple,Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl⟩
  exact ⟨List.mem_toFinset.mpr (List.mem_map_of_mem h₁),
    by rw [Cone.High.retained_card, hd], (Positive.Record.sound (Positive.checked_record h₁)).2.2⟩

/-- Extensional comparison with the positive inventory using all 64 bits
of the actual mask. The signed orbit can change the names of contacts. -/
theorem key_iff {k : ℕ} :
    k ∈ keyList ↔ k ∈ Positive.accepted ∧ (unpack k).card = 12 := by
  constructor
  · intro hk
    obtain ⟨⟨k,a,m⟩,hl,rfl⟩ := List.mem_map.mp hk
    change k ∈ Positive.accepted ∧ (unpack k).card = 12
    obtain ⟨ha,hc,σ,d,hs⟩ := address hl
    exact ⟨ha,by rw [← hs,Transport.card_mask,hc]⟩
  · rintro ⟨hk,hc⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    obtain ⟨σ,d,hs⟩ := (Positive.Record.sound (Positive.checked_record he)).2.2
    rw [← hs,Transport.card_mask,Cone.High.retained_card] at hc
    refine List.mem_map.mpr ⟨Cone.High.triple e,?_,rfl⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨he,decide_eq_true (by omega)⟩)

end QubitSettings.Seven.Census.Deletion.Ten
