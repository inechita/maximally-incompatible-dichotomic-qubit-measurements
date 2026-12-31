import QubitMeasurements.Seven.TenComparison
import QubitMeasurements.Seven.LossExchange

/-!
# Ordinary comparisons after exact row exchanges

The initial cone has no marked-frame credit hypothesis. Only mass and the
off-diagonal forms have to agree across an exchange. Each resulting
subcone has its own paid selector, including on ties.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
local notation "V" => EuclideanSpace ℝ (Fin 3)

def Bounded {n : ℕ} (B : Data n) (E : Finset (Fin n)) : Prop :=
  ∀ {x : Fin 7 → V} {w : Fin n → ℝ}, Expansion B x w →
    Supported w E → normSum x < benchmark

variable {n N d : ℕ} {C D E : Finset (Fin n)} {B : Data n}

theorem transfer (hc : C.Nonempty) (hd : Disjoint C D) (he : D ⊆ E)
    (hb : ∀ a b, ∑ j ∈ C, component B a b j = ∑ j ∈ D, component B a b j)
    (branches : ∀ i ∈ C, Bounded B (E.erase i)) : Bounded B E := by
  intro x w h hs
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image C w hc
  have hp (j) : 0 ≤ shift w C D i j := by
    refine add_nonneg (sub_nonneg.mpr ?_) (ite_nonneg (h.pos i) le_rfl)
    split
    · exact hmin j ‹_›
    · exact h.pos j
  have hf := carry (B' := B) h hp h.diagonal (fun a b => shift_sum i w _ (hb a b))
  apply branches i hi hf
  intro j hj
  by_cases e : j = i
  · subst j
    simp [shift,hi,Finset.disjoint_left.mp hd hi]
  have ho : j ∉ E := fun h => hj (Finset.mem_erase.mpr ⟨e,h⟩)
  have hn : j ∉ D := fun h => ho (he h)
  apply le_antisymm _ (hp j)
  simp [shift,hs j ho,hn,ite_nonneg (h.pos i) (le_refl 0)]

theorem from_selector {A : Data N} {r : Fin d → Fin N}
    (s : Fin n → Fin d)
    (hd : ∀ j a, (select A r).form j a a = 0)
    (hm : ∀ j ∈ E, ∀ a b,
      component (select A r) a b (s j) = 60 * component B a b j)
    (pa : Payable A) (pr : Proves A r) : Bounded B E := by
  intro x w h hs
  apply pr pa (w := deposit s w 60)
  exact carry h (deposit_nonneg h.pos s 60) hd (fun a b =>
    deposit_sum hs s (z := 60) (by decide) (component B a b) _
      (fun j hj => hm j hj a b))

theorem canonical {k m : ℕ} {a : Fin 11} {f : Thirteen.Family n a m}
    (hf : Reads B f) (hp : Bounded B Finset.univ) (key : Place)
    (hk : Transport.mask key.σ key.d (Interpolation.retained a m) = unpack k) :
    Nine.Canonical (· < benchmark) k := by
  intro x hc he
  rw [← hk] at he
  have h := Transport.switch_related key.σ key.d x
  have hy := (Transport.exact_switch_iff key.σ key.d x (Interpolation.retained a m)).mpr he
  obtain ⟨w,hw⟩ := hf.expand (h.cap.trans_le hc) hy
  change normSum x < benchmark
  rw [← h.length]
  exact hp hw (fun i hi => (hi (Finset.mem_univ i)).elim)

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
