import QubitMeasurements.Seven.FifteenScore
import QubitMeasurements.Seven.PhysicalEndpoint

/-!
# Residual weak and strict comparisons after the fifteen-contact theorem

Keep all of the original chamber and exact-contact predicates. The two
additional fourteen-contact orbits are removed by the same closed-face
bound as the second fifteen-contact case. No census at a lower height
is assumed.
-/

namespace QubitSettings.Seven.Census.Deletion

open ContactRank (Realized Passes)
open Transport (Exact)

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => Fin 64

def Lower (a : Fin 11) (m : ℕ) : Prop :=
  m < 2^22 ∧ Passes (kept a m) ∧ 12 ≤ (kept a m).card ∧ (kept a m).card ≤ 14 ∧
    ¬ Orbit 169384875313 (kept a m) ∧ ¬ Orbit 845524451021253 (kept a m)

def Comparison (p : ℝ → Prop) : Prop :=
  ∀ (a : Fin 11) (m : ℕ), Lower a m → Realized (kept a m) →
    ∀ x : Fin 7 → V, maxSignedSum x = 1 → Exact x (kept a m) → p (normSum x)

theorem reduce_middle {a : Fin 11} {m : ℕ} {x : Fin 7 → V}
    (h : Middle a m) (hc : maxSignedSum x ≤ 1) (he : Exact x (kept a m)) :
    normSum x < benchmark ∨ Lower a m := by
  obtain ⟨hm,hp,hlo,hhi⟩ := h
  by_cases hn : (kept a m).card = 15
  · exact .inl (Fifteen.strict hc he hn)
  by_cases ha : Orbit 169384875313 (kept a m)
  · obtain ⟨σ,d,ha⟩ := ha
    rw [← ha] at he
    exact .inl (Thirteen.MarkedPair.strict_higher σ d (by decide +kernel) hc he)
  by_cases hb : Orbit 845524451021253 (kept a m)
  · obtain ⟨σ,d,hb⟩ := hb
    rw [← hb] at he
    exact .inl (Thirteen.MarkedPair.strict_higher σ d (by decide +kernel) hc he)
  exact .inr ⟨hm,hp,hlo,by omega,ha,hb⟩

theorem lower_iff {p : ℝ → Prop} (hl : ∀ u, u < benchmark → p u) :
    (∀ (a : Fin 11) (m : ℕ), Middle a m → Realized (kept a m) →
      ∀ x : Fin 7 → V, maxSignedSum x = 1 → Exact x (kept a m) → p (normSum x)) ↔
    Comparison p := by
  constructor
  · intro h a m hm
    obtain ⟨hb,hp,hlo,hhi,_⟩ := hm
    exact h a m ⟨hb,hp,hlo,by omega⟩
  · intro h a m hm hr x hc he
    rcases reduce_middle hm hc.le he with hu|hu
    · exact hl _ hu
    exact h a m hu hr x hc he

theorem value_iff_lower : R 7 = 4 / 3 + 1 / √3 ↔ Comparison (· ≤ benchmark) :=
  value_iff_middle.trans (lower_iff (fun _ h => h.le))

theorem strict_iff_lower : StrictMiddle ↔ Comparison (· < benchmark) :=
  lower_iff fun _ h => h

theorem visibility_iff_lower :
    Physical.gamma = 3 / (4 + √3) ↔ Comparison (· ≤ benchmark) :=
  Physical.gamma_iff_value.trans value_iff_lower

theorem equality_iff_lower :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      Comparison (· < benchmark) :=
  Physical.threshold_and_unique_iff.trans strict_iff_lower

end QubitSettings.Seven.Census.Deletion
