import QubitMeasurements.Seven.CensusWalkValue

/-! Reduction to the remaining heights. Existence needs only a selected optimizer. The all-optimizer statement has a separate universal contact requirement. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open ContactRank (Passes Realized contacts exact_contacts)
open CubeWinner (Carries)
open Transport (Exact)

local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem card_of_rotated {x : Fin 7 → V} (h : Rotated x witness) : (contacts x).card = 16 := by
  obtain ⟨σ,d,hs⟩ := CubeWinner.orbit_exact h
  have ho : Orbit CubeWinner.key (contacts x) :=
    ⟨σ,d,Finset.ext fun t => (hs t).symm.trans (exact_contacts x t)⟩
  exact ho.sixteen

theorem value_iff_sixteen :
    R 7 = 4 / 3 + 1 / √3 ↔
      ∃ x : Fin 7 → V, maxSignedSum x = 1 ∧ normSum x = R 7 ∧ (contacts x).card = 16 := by
  constructor
  · intro h
    have hw : Rotated witness witness :=
      related_iff_rotated.mp
        ⟨LinearIsometryEquiv.refl ℝ _,Equiv.refl _,fun _ => 1,by intro i; exact (one_smul ℤˣ _).symm⟩
    exact ⟨witness,witness_cap,witness_length.trans (benchmark_eq.trans h.symm),card_of_rotated hw⟩
  · rintro ⟨x,hc,hl,ht⟩
    exact CubeWinner.value_iff.mpr ⟨x,hc.le,hl,
      carries_of_card hc.le (deletion_gap.trans_eq hl.symm) (exact_contacts x) ht.ge⟩

theorem classification_iff_sixteen :
    (R 7 = 4 / 3 + 1 / √3 ∧
      ∀ x : Fin 7 → V, maxSignedSum x ≤ 1 → (normSum x = R 7 ↔ Rotated x witness)) ↔
    (∀ x : Fin 7 → V, maxSignedSum x = 1 → normSum x = R 7 → (contacts x).card = 16) := by
  constructor
  · exact fun h x hc hl => card_of_rotated ((h.2 x hc.le).mp hl)
  · intro h
    exact CubeWinner.classification_iff.mpr fun x hc hl =>
      carries_of_card hc.le (deletion_gap.trans_eq hl.symm) (exact_contacts x) (h x hc hl).ge

def Middle (a : Fin 11) (m : ℕ) : Prop :=
  m < 2^22 ∧ Passes (kept a m) ∧ 12 ≤ (kept a m).card ∧ (kept a m).card ≤ 15

theorem middle_or_listed {a : Fin 11} {m : ℕ} (hm : m < 2^22) (hp : Passes (kept a m)) :
    Middle a m ∨ Listed (kept a m) := by
  rcases deletion_cases a m hp with h | h
  · exact .inr h.2.2
  · exact .inl ⟨hm,hp,h⟩

theorem value_iff_middle :
    R 7 = 4 / 3 + 1 / √3 ↔
    ∀ (a : Fin 11) (m : ℕ), Middle a m → Realized (kept a m) →
      ∀ x : Fin 7 → V, maxSignedSum x = 1 → Exact x (kept a m) → normSum x ≤ benchmark := by
  constructor
  · intro h _ _ _ _ x hc _
    exact ((isGreatest_R 7).2 ⟨x,hc.le,rfl⟩).trans_eq (h.trans benchmark_eq.symm)
  · intro b
    obtain ⟨x,a,m,hm,hc,hl,he,hp,hr⟩ := Arrangement.selected_deletion
    have hb : normSum x ≤ benchmark := by
      by_cases e : 16 ≤ (kept a m).card
      · exact (large_score hc.le he e).1
      · exact b a m ⟨hm,hp,hp.1,by omega⟩ hr x hc he
    exact (le_antisymm (hl.symm.le.trans hb) benchmark_le_R).trans benchmark_eq

end QubitSettings.Seven.Census.Deletion
