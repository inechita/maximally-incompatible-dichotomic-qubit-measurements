import QubitMeasurements.Seven.LossPush

/-! Complementary weighted and ordinary estimates. An optional exchange
preserves mass, each signed Gram entry, and the strict body deficit. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts A4 Interpolation NineGroups
noncomputable section
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "J" => Fin 7
variable {n N : ℕ} {x : J → V3} {w : Fin n → ℝ}
open MarkedPair (scaled size scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum
  eta eta_range length_bound)
variable {B : Data n} {C D E : Finset (Fin n)}
set_option maxHeartbeats 1500000

theorem solve (hb : Body B) (hd : Disjoint C D) (hc : C ⊆ E) (pr : Paid B C D E)
    (branches : ∀ i ∈ C, Scarce B C D E i) : Ready B E := by
  intro x w h gap hs
  by_cases hr : Rich w C D
  · exact rich_strict h hb gap hd hc hs pr hr
  obtain ⟨i,hi,_,_,hm⟩ := blend h.pos hs hd hc hr
  exact branches i hi h hm

theorem weaken {F : Finset (Fin n)} (h : Ready B E) (hs : F ⊆ E) : Ready B F := by
  intro x w hw gap hf
  exact h hw gap (fun i hi => hf i fun e => hi (hs e))

def shift (w : Fin n → ℝ) (C D : Finset (Fin n)) (i j : Fin n) :=
  w j - (if j ∈ C then w i else 0) + (if j ∈ D then w i else 0)

theorem shift_sum (i : Fin n) (w : Fin n → ℝ) (f : Fin n → ℤ)
    (he : ∑ j ∈ C, f j = ∑ j ∈ D, f j) :
    ∑ j, shift w C D i j * (f j : ℝ) = ∑ j, w j * (f j : ℝ) := by
  have he' : (∑ j ∈ C, (f j : ℝ)) = ∑ j ∈ D, (f j : ℝ) := by exact_mod_cast he
  simp only [shift,add_mul,sub_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum,he']
  ring

theorem exchange (hc : C.Nonempty) (hd : Disjoint C D) (he : D ⊆ E)
    (hb : ∀ a b, ∑ j ∈ C, component B a b j = ∑ j ∈ D, component B a b j)
    (hv : ∑ j ∈ C, B.credit j = ∑ j ∈ D, B.credit j)
    (branches : ∀ i ∈ C, Ready B (E.erase i)) : Ready B E := by
  intro x w h gap hs
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image C w hc
  have hp (j) : 0 ≤ shift w C D i j := by
    refine add_nonneg (sub_nonneg.mpr ?_) (ite_nonneg (h.pos i) le_rfl)
    split
    · exact hmin j ‹_›
    · exact h.pos j
  have hf := carry (B' := B) h hp h.diagonal (fun a b => shift_sum i w _ (hb a b))
  apply branches i hi hf
  · have ht : NineGroups.total B (shift w C D i) = NineGroups.total B w := by
      simpa [NineGroups.total,component] using shift_sum i w _ (hb 0 0)
    rw [ht,fees,shift_sum i w _ hv]
    exact gap
  intro j hj
  by_cases e : j = i
  · subst j
    simp [shift,hi,Finset.disjoint_left.mp hd hi]
  have ho : j ∉ E := fun h => hj (Finset.mem_erase.mpr ⟨e,h⟩)
  have hn : j ∉ D := fun h => ho (he h)
  apply le_antisymm _ (hp j)
  simp [shift,hs j ho,hn,ite_nonneg (h.pos i) (le_refl 0)]

end

end QubitSettings.Seven.Census.Thirteen.Loss
