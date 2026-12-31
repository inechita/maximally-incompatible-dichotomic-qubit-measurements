import QubitMeasurements.Seven.CoverBounds

/-!
# Monotonicity of the doubled-contact argument under additional ties

For (14,4), the canonical key adds word 28 to (13,35). No optimizing
hypothesis is used by the inherited upper bound.
-/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

open SixContacts
local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem Admits.superset {k l : ℕ} (h : Admits k) (hs : unpack k ⊆ unpack l) :
    Admits l := by
  intro σ d x hc he
  apply h σ d x hc
  intro t ht
  apply he
  unfold Transport.mask at ht ⊢
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ht
  exact Finset.mem_map.mpr ⟨q,hs hq,rfl⟩

theorem case14four : Admits 27682427719 :=
  case35.superset (by decide +kernel)

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V}

theorem benchmark14four (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 27682427719))) :
    normSum x < benchmark :=
  (case14four.inclusion σ d hc fun t h => (he t).mpr h).trans A4.benchmark_lower

theorem benchmark14four_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 27682427719))) :
    normSum x / maxSignedSum x < benchmark :=
  (case14four.ratio σ d hx he).trans A4.benchmark_lower

end QubitSettings.Seven.Census.Thirteen.Doubled
