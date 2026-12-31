import QubitMeasurements.Seven.Single266

/-! Remove only the two proved optimizer keys from the previous list. The feasibility ledger is unchanged. -/

namespace QubitSettings.Seven.Census.Thirteen.Single

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

def closedKeys : Finset ℕ := {274912391767,4398050319643}

def open13 := Twin.open13 \ closedKeys
def openAll := Twin.openAll \ closedKeys

def pending := Twin.pending.filter fun q => decide (q.2.1 ∉ closedKeys)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem schedule :
    Twin.pending.filter (fun q => decide (q.2.1 ∈ closedKeys)) =
      [((13,121),274912391767,.anchor),((13,266),4398050319643,.anchor)] := by decide +kernel

theorem group_sizes :
    pending.length = 39 ∧
    (pending.filter fun q => q.2.2.group == 2).length = 14 ∧
    (pending.filter fun q => q.2.2.group == 3).length = 22 ∧
    (pending.filter fun q => q.2.2.group == 4).length = 3 := by decide +kernel

theorem first_pending : pending.head? = some ((13,50),60132840471,.block1 6) := by decide +kernel

theorem pending_keys : open13 = (pending.map (fun q => q.2.1)).toFinset := by
  rw [open13, Twin.pending_keys]
  decide +kernel

theorem fresh : closedKeys ⊆ Twin.open13 := by
  rw [Twin.pending_keys]
  decide +kernel

theorem fresh_all : closedKeys ⊆ Twin.openAll := by
  intro k hk
  obtain ⟨hp,hhp⟩ := Finset.mem_sdiff.mp (fresh hk)
  refine Finset.mem_sdiff.mpr ⟨?_,hhp⟩
  obtain ⟨hh,he⟩ := Finset.mem_sdiff.mp hp
  refine Finset.mem_sdiff.mpr ⟨?_,he⟩
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hh
  obtain ⟨hm,hr⟩ := Finset.mem_erase.mp hs
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hm,A4.Boxes.remaining_subset hr⟩,hn⟩

theorem open13_card : open13.card = 39 := by
  rw [open13, Finset.card_sdiff_of_subset fresh, Twin.open13_card]
  decide +kernel

theorem openAll_card : openAll.card = 4260 := by
  rw [openAll, Finset.card_sdiff_of_subset fresh_all, Twin.openAll_card]
  decide +kernel

theorem remove_optimizer (S : Finset ℕ) (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ S ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ S \ closedKeys ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  ⟨fun ⟨hk,he⟩ => ⟨Finset.mem_sdiff.mpr ⟨hk, fun h =>
    by
    simp only [closedKeys,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact (strict121 σ d hc he).ne ho
    · exact (strict266 σ d hc he).ne ho⟩,he⟩,
    fun ⟨hk,he⟩ => ⟨(Finset.mem_sdiff.mp hk).1,he⟩⟩

theorem optimizer13 (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ Positive.inventory ∧ (unpack k).card = 13 ∧
        Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ open13 ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (Twin.optimizer13 k σ d hc ho).trans (remove_optimizer _ k σ d hc ho)

theorem optimizerAll (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ openAll ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (Twin.optimizerAll k σ d hc ho).trans (remove_optimizer _ k σ d hc ho)

end

end QubitSettings.Seven.Census.Thirteen.Single
