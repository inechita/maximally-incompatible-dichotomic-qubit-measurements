import QubitMeasurements.Seven.CoverBounds

/-! Remove just the two proved masks from the optimizer list.
All prior geometric feasibility statements are retained. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

def closedKeys : Finset ℕ := {27413992263,5239879106983}

def open13 := SixContacts.open13 \ closedKeys
def openAll := SixContacts.openAll \ closedKeys

def pending := SixContacts.pending.filter fun q => decide (q.2.1 ∉ closedKeys)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem schedule :
    SixContacts.pending.filter (fun q => decide (q.2.1 ∈ closedKeys)) =
      [((13,35),27413992263,.block1 8), ((13,280),5239879106983,.block1 8)] := by decide +kernel

theorem group_sizes :
    pending.length = 42 ∧
    (pending.filter fun q => q.2.2.group == 2).length = 17 ∧
    (pending.filter fun q => q.2.2.group == 3).length = 22 ∧
    (pending.filter fun q => q.2.2.group == 4).length = 3 := by decide +kernel

theorem first_pending : pending.head? = some ((13,50),60132840471,.block1 6) := by decide +kernel

theorem pending_keys : open13 = (pending.map (fun q => q.2.1)).toFinset := by
  rw [open13, SixContacts.pending_keys]
  decide +kernel

theorem fresh : closedKeys ⊆ SixContacts.open13 := by
  rw [SixContacts.pending_keys]
  decide +kernel

theorem fresh_all : closedKeys ⊆ SixContacts.openAll := by
  intro k hk
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp (fresh hk)
  obtain ⟨hm,hr⟩ := Finset.mem_erase.mp hs
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hm,A4.Boxes.remaining_subset hr⟩,hn⟩

theorem open13_card : open13.card = 42 := by
  rw [open13, Finset.card_sdiff_of_subset fresh, SixContacts.open13_card]
  decide +kernel

theorem openAll_card : openAll.card = 4263 := by
  rw [openAll, Finset.card_sdiff_of_subset fresh_all, SixContacts.openAll_card]
  decide +kernel

theorem cases_checked {k : ℕ} (h : k ∈ closedKeys) : Admits k := by
  simp only [closedKeys, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl
  · exact case35
  · exact case280

theorem remove_optimizer (S : Finset ℕ) (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ S ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ S \ closedKeys ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  ⟨fun ⟨hk,he⟩ => ⟨Finset.mem_sdiff.mpr ⟨hk, fun h =>
    ((cases_checked h).strict σ d hc he).ne ho⟩,he⟩,
    fun ⟨hk,he⟩ => ⟨(Finset.mem_sdiff.mp hk).1,he⟩⟩

theorem optimizer13 (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ Positive.inventory ∧ (unpack k).card = 13 ∧
        Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ open13 ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (SixContacts.optimizer13 k σ d hc ho).trans (remove_optimizer _ k σ d hc ho)

theorem optimizerAll (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ openAll ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (SixContacts.optimizerAll k σ d hc ho).trans (remove_optimizer _ k σ d hc ho)

end QubitSettings.Seven.Census.Thirteen.Doubled
