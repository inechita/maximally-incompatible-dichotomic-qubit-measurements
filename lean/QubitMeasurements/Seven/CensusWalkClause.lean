import QubitMeasurements.Seven.CensusWalkBounds

/-! Two necessary tests become forbidden subsets. An outside probe uses every positive coefficient. A retained center with four distinct retained neighbors violates the degree bound. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open ContactRank (Passes neighbors)
open Interpolation (tope table)
open Parallel (toggle)

def Hit (S : Finset W) (m : ℕ) : Prop := ¬ unpack m ⊆ S

def Support (a : Fin 11) (m : ℕ) (t : W) : Prop :=
  t ∉ template a ∧ ∀ k, 0 < table a t k → m.testBit (tope a k).val = true

def Star (m : ℕ) (t : W) (i j k l : Fin 7) : Prop :=
  i < j ∧ j < k ∧ k < l ∧ m.testBit t.val = true ∧
  m.testBit (toggle i t).val = true ∧ m.testBit (toggle j t).val = true ∧
  m.testBit (toggle k t).val = true ∧ m.testBit (toggle l t).val = true

instance (a : Fin 11) (m : ℕ) (t : W) : Decidable (Support a m t) := by
  unfold Support
  infer_instance

instance (m : ℕ) (t : W) (i j k l : Fin 7) : Decidable (Star m t i j k l) := by
  unfold Star
  infer_instance

variable {S : Finset W} {a : Fin 11} {m : ℕ} {t : W}

theorem support_hit (hp : Passes S) (hs : S ⊆ (template a).toFinset)
    (h : Support a m t) : Hit S m := by
  intro hu
  have ht : t ∉ S := fun ht => h.1 (List.mem_toFinset.mp (hs ht))
  obtain ⟨k,hk,hn⟩ := hp.2.2.2 a t ht
  exact hn (hu (mem.mpr (h.2 k hk)))

theorem star_hit (hp : Passes S) {i j k l : Fin 7} (h : Star m t i j k l) : Hit S m := by
  intro hu
  obtain ⟨hij,hjk,hkl,ht,hi,hj,hk,hl⟩ := h
  have aux (u : Fin 7) (e : m.testBit (toggle u t).val = true) : u ∈ neighbors S t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu (mem.mpr e)⟩
  have sub : ({i,j,k,l} : Finset (Fin 7)) ⊆ neighbors S t := by
    simp [Finset.insert_subset_iff,aux i hi,aux j hj,aux k hk,aux l hl]
  have hc : ({i,j,k,l} : Finset (Fin 7)).card = 4 := by
    simp [Finset.card_insert_of_notMem,hij.ne,hjk.ne,hkl.ne,(hij.trans hjk).ne,
      (hjk.trans hkl).ne,((hij.trans hjk).trans hkl).ne]
  have hb := (Finset.card_le_card sub).trans (hp.2.1 t (hu (mem.mpr ht)))
  omega

end QubitSettings.Seven.Census.Deletion
