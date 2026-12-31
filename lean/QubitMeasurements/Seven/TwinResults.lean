import QubitMeasurements.Seven.TwinExclude

/-! Remove only the proved optimizer key from the previous list. The feasibility ledger is unchanged. -/

namespace QubitSettings.Seven.Census.Thirteen.Twin

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

def closedKeys : Finset ℕ := {246780231221331}

def open13 := Doubled.open13 \ closedKeys
def openAll := Doubled.openAll \ closedKeys

def pending := Doubled.pending.filter fun q => decide (q.2.1 ∉ closedKeys)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem schedule :
    Doubled.pending.filter (fun q => decide (q.2.1 ∈ closedKeys)) =
      [((13,432),246780231221331,.two_splits)] := by decide +kernel

theorem group_sizes :
    pending.length = 41 ∧
    (pending.filter fun q => q.2.2.group == 2).length = 16 ∧
    (pending.filter fun q => q.2.2.group == 3).length = 22 ∧
    (pending.filter fun q => q.2.2.group == 4).length = 3 := by decide +kernel

theorem first_pending : pending.head? = some ((13,50),60132840471,.block1 6) := by decide +kernel

theorem pending_keys : open13 = (pending.map (fun q => q.2.1)).toFinset := by
  rw [open13, Doubled.pending_keys]
  decide +kernel

theorem fresh : closedKeys ⊆ Doubled.open13 := by
  rw [Doubled.pending_keys]
  decide +kernel

theorem fresh_all : closedKeys ⊆ Doubled.openAll := by
  intro k hk
  obtain ⟨hh,he⟩ := Finset.mem_sdiff.mp (fresh hk)
  refine Finset.mem_sdiff.mpr ⟨?_,he⟩
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hh
  obtain ⟨hm,hr⟩ := Finset.mem_erase.mp hs
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hm,A4.Boxes.remaining_subset hr⟩,hn⟩

theorem open13_card : open13.card = 41 := by
  rw [open13, Finset.card_sdiff_of_subset fresh, Doubled.open13_card]
  decide +kernel

theorem openAll_card : openAll.card = 4262 := by
  rw [openAll, Finset.card_sdiff_of_subset fresh_all, Doubled.openAll_card]
  decide +kernel

theorem remove_optimizer (S : Finset ℕ) (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ S ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ S \ closedKeys ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  ⟨fun ⟨hk,he⟩ => ⟨Finset.mem_sdiff.mpr ⟨hk, fun h =>
    by
    have hh : k = 246780231221331 := Finset.mem_singleton.mp h
    subst k
    exact (strict432 σ d hc he).ne ho⟩,he⟩,
    fun ⟨hk,he⟩ => ⟨(Finset.mem_sdiff.mp hk).1,he⟩⟩

theorem optimizer13 (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ Positive.inventory ∧ (unpack k).card = 13 ∧
        Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ open13 ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (Doubled.optimizer13 k σ d hc ho).trans (remove_optimizer _ k σ d hc ho)

theorem optimizerAll (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ openAll ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (Doubled.optimizerAll k σ d hc ho).trans (remove_optimizer _ k σ d hc ho)

end

end QubitSettings.Seven.Census.Thirteen.Twin
