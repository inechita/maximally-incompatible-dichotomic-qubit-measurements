import QubitMeasurements.Seven.TenDoubleAngle

/-! The two local placements, both normalizations and the exact residual. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

open Transport (Exact mask switch)
open Thirteen.SixContacts (AtMax)
local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → V} {d : Site}

/-- The projection is a strict lower bound only under competition. -/
def Large (x : Fin 7 → V) : Prop :=
  ∃ s, Angle x s ∧ 1469/10000 < s ∧ 5217/10000*‖centre x‖ < ‖x 0+x 1‖

theorem large_of_data {S : Finset (Fin 64)}
    (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hp : ∀ i, 0 < ‖x i‖)
    (h : ∃ u s ξ μ, Reduced x u S 0 1 39 32 s ξ μ)
    (hm : Mark S 0 1 4 39 32 ∧ Active S 32 0 ∧ Active S 32 1)
    (hl : benchmark ≤ normSum x) : Large x := by
  obtain ⟨u,s,ξ,μ,hr⟩ := h
  have ha := angle hr hc he hp hm.1.1 hm.1.2.1 hm.2.1 hm.2.2
  exact ⟨s,ha,ha.cut hp hc hl⟩

theorem large1794 (h : Model site1794 x) (hl : benchmark ≤ normSum x) : Large x :=
  large_of_data h.1 h.2.1 h.2.2.1 h.2.2.2 native1794 hl

theorem large2170 (h : Model site2170 x) (hl : benchmark ≤ normSum x) : Large x :=
  large_of_data h.1 h.2.1 h.2.2.1 h.2.2.2 native2170 hl

theorem lower (hd : d = site1794 ∨ d = site2170)
    (h : Model d x) (hl : benchmark ≤ normSum x) : Large x := by
  rcases hd with rfl|rfl
  · exact large1794 h hl
  · exact large2170 h hl

theorem small (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hs : ‖x 0+x 1‖ ≤ 5217/10000 * ‖centre x‖) : normSum x < benchmark := by
  by_contra! hl
  obtain ⟨_,_,_,h₁⟩ := lower hd h hl
  exact h₁.not_ge hs

/-- No weakening of the exclusion. It remains to handle only large
competitive models. -/
theorem residual_iff (hd : d = site1794 ∨ d = site2170) :
    Nine.Canonical (· < R 7) d.key ↔
      ∀ y, Model d y → benchmark ≤ normSum y → Large y → normSum y < R 7 := by
  rw [exclusion_iff]
  constructor
  · exact fun h y hy _ _ => h y hy
  · intro h y hy
    rcases lt_or_ge (normSum y) benchmark with hl | hl
    · exact hl.trans_le benchmark_le_R
    · exact h y hy hl (lower hd hy hl)

def TestedLarge (d : Site) (l : ℝ) : Prop :=
  l < R 7 ∨ ∃ y, Model d y ∧ Large y ∧ normSum y = l

theorem tested_large (hd : d = site1794 ∨ d = site2170) :
    Nine.Canonical (TestedLarge d) d.key := by
  intro y hc he
  rcases lt_or_eq_of_le ((isGreatest_R 7).2 ⟨y,hc,rfl⟩ : normSum y ≤ R 7) with h | h
  · exact .inl h
  · have ht := transport d hc he h
    have hl := (Transport.switch_related d.place.σ d.place.d y).length
    exact .inr ⟨_,ht,lower hd ht (by rw [hl,h]; exact benchmark_le_R),hl⟩

theorem signed_large (hd : d = site1794 ∨ d = site2170)
    (σ : Equiv.Perm (Fin 7)) (e : Fin 7 → ℤˣ) (hc : maxSignedSum x ≤ 1)
    (he : Exact x (mask σ e (unpack d.key))) :
    TestedLarge d (normSum x) := Nine.signed (tested_large hd) σ e hc he

theorem ratio_large (hd : d = site1794 ∨ d = site2170)
    (σ : Equiv.Perm (Fin 7)) (e : Fin 7 → ℤˣ) (hx : x ≠ 0)
    (he : AtMax x (mask σ e (unpack d.key))) :
    TestedLarge d (normSum x / maxSignedSum x) := Nine.signed_ratio (tested_large hd) σ e hx he

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
