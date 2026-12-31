import QubitMeasurements.Seven.EightScore

/-! Exact residual for value and uniqueness after removing fourteen contacts. -/

namespace QubitSettings.Seven.Census.Deletion.Eight

open ContactRank (Realized)
open Transport (Exact)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => Fin 64

def Pending (S : Finset W) : Prop :=
  S.card = 12 ∨ (S.card = 13 ∧
    (¬ Listed S ∨ ∃ k ∈ Ledger.pending13.map Prod.snd, Orbit k S))

def Remaining (p : ℝ → Prop) : Prop :=
  ∀ (a : Fin 11) (m : ℕ), Lower a m → Realized (kept a m) → Pending (kept a m) →
    ∀ x : Fin 7 → V, maxSignedSum x = 1 → Exact x (kept a m) → p (normSum x)

theorem reduce {p : ℝ → Prop} (hp : ∀ r, r < benchmark → p r) :
    Ledger.Residual p ↔ Remaining p := by
  constructor
  · intro h a m hl hr ho
    apply h a m hl hr
    rcases ho with h | ⟨hn,h | h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨hn,h⟩))
  · intro h a m hl hr ho x hc he
    by_cases hn : (kept a m).card = 14
    · exact hp _ (strict hc.le he hn)
    apply h a m hl hr _ x hc he
    have lo := hl.2.2.1
    have hi := hl.2.2.2.1
    rcases ho with h | hu | ⟨ht,hk⟩ | ⟨ht,-⟩
    · exact .inl h
    · by_cases ht : (kept a m).card = 12
      · exact .inl ht
      exact .inr ⟨by omega,.inl hu⟩
    · exact .inr ⟨ht,.inr hk⟩
    · exact (hn ht).elim

theorem value_iff : R 7 = 4 / 3 + 1 / √3 ↔ Remaining (· ≤ benchmark) :=
  Ledger.value_iff.trans (reduce (fun _ h => h.le))

theorem strict_iff : StrictMiddle ↔ Remaining (· < benchmark) :=
  Ledger.strict_iff.trans (reduce (fun _ h => h))

theorem gamma_iff : Physical.gamma = 3 / (4 + √3) ↔ Remaining (· ≤ benchmark) :=
  Ledger.gamma_iff.trans (reduce (fun _ h => h.le))

theorem gamma_and_unique_iff :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      Remaining (· < benchmark) :=
  Ledger.gamma_and_unique_iff.trans (reduce (fun _ h => h))

end QubitSettings.Seven.Census.Deletion.Eight
