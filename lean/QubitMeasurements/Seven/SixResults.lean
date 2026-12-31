import QubitMeasurements.Seven.SixScale

/-!
# Optimizer-only filtering of the supplied records

The proved keys match all three proposed six-contact tasks. The
proof of strictness uses their actual certificates, independently
of the tags. The feasibility lists are unchanged.
-/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

def closedKeys : Finset ℕ := {16106430695,16240368907,2674055228534835}

def open13 := A4.Boxes.open13 \ closedKeys
def openAll := A4.Boxes.openAll \ closedKeys

def pending := Cycles.retained.filter fun q =>
  decide (q.2.1 ≠ 15036883175 ∧ q.2.1 ∉ closedKeys)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem schedule :
    Cycles.retained.filter (fun q => decide (q.2.2 = .six_contacts)) =
      [((13,13),16106430695,.six_contacts), ((13,19),16240368907,.six_contacts),
       ((13,601),2674055228534835,.six_contacts)] := by decide +kernel

theorem group_sizes :
    pending.length = 44 ∧
    (pending.filter fun q => q.2.2.group == 2).length = 17 ∧
    (pending.filter fun q => q.2.2.group == 3).length = 24 ∧
    (pending.filter fun q => q.2.2.group == 4).length = 3 := by decide +kernel

theorem first_pending : pending.head? = some ((13,35),27413992263,.block1 8) := by decide +kernel

theorem pending_keys : open13 = (pending.map (fun q => q.2.1)).toFinset := by
  rw [open13, A4.Boxes.open13, Zeros.retained_keys]
  decide +kernel

theorem fresh : closedKeys ⊆ A4.Boxes.open13 := by
  rw [A4.Boxes.open13, Zeros.retained_keys]
  decide +kernel

theorem fresh_all : closedKeys ⊆ A4.Boxes.openAll := by
  intro k hk
  obtain ⟨hn,hm⟩ := Finset.mem_erase.mp (fresh hk)
  exact Finset.mem_erase.mpr ⟨hn,A4.Boxes.remaining_subset hm⟩

theorem open13_card : open13.card = 44 := by
  rw [open13, Finset.card_sdiff_of_subset fresh, A4.Boxes.open13_card]
  decide +kernel

theorem openAll_card : openAll.card = 4265 := by
  rw [openAll, Finset.card_sdiff_of_subset fresh_all, A4.Boxes.openAll_card]
  decide +kernel

theorem cases_checked {k : ℕ} (h : k ∈ closedKeys) : Case k := by
  simp only [closedKeys, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact case13
  · exact case19
  · exact case601

theorem classical_ratio {k : ℕ} (h : k ∈ closedKeys)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack k))) :
    normSum x / maxSignedSum x < 9553 / 5000 :=
  (cases_checked h).ratio σ d hx he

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
  (A4.Boxes.optimizer13 k σ d hc ho).trans (remove_optimizer _ k σ d hc ho)

theorem optimizerAll (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ openAll ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (A4.Boxes.optimizerAll k σ d hc ho).trans (remove_optimizer _ k σ d hc ho)

end QubitSettings.Seven.Census.Thirteen.SixContacts
