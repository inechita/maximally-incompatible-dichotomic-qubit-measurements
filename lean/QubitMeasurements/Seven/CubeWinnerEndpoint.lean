import QubitMeasurements.Seven.CubeWinnerRatio

/-! Endpoint reduction. The existence and the universal contact obligations have different quantifiers. Neither is assumed here. The zero tuple is excluded only from the ratio statements. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

/-- At least the sixteen specified pairs are tight after relabeling and switching. -/
def Carries (x : Fin 7 → V3) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ), TightOn x (Transport.mask σ d (unpack key))

theorem orbit_carries (h : Rotated x witness) : Carries x := by
  obtain ⟨σ,d,he⟩ := orbit_exact h
  exact ⟨σ,d,fun i hi => (he i).mpr hi⟩

theorem witness_carries : Carries witness :=
  orbit_carries (related_iff_rotated.mp
    ⟨LinearIsometryEquiv.refl ℝ _,Equiv.refl _,fun _ => 1,by intro i; exact (one_smul ℤˣ _).symm⟩)

theorem optimizer_cap (hc : maxSignedSum x ≤ 1) (he : normSum x = R 7) :
    maxSignedSum x = 1 := by
  have hp := benchmark_pos.trans_le benchmark_le_R
  have hx : x ≠ 0 := by
    intro hz
    have hh : 0 < normSum x := by rw [he]; exact hp
    rw [hz] at hh
    simp [normSum] at hh
  obtain ⟨hy,_,hl⟩ := Rectangle.normalize_spec hx (all_maximizers x)
  have hle : normSum (Rectangle.normalize x) ≤ R 7 :=
    (isGreatest_R 7).2 ⟨_,hy,rfl⟩
  rw [hl,he,div_le_iff₀ (cap_pos hx)] at hle
  exact le_antisymm hc (le_of_mul_le_mul_left (by simpa only [mul_one] using hle) hp)

theorem winning_optimizer (hc : maxSignedSum x ≤ 1) (he : normSum x = R 7) (h : Carries x) :
    R 7 = benchmark ∧ Rotated x witness := by
  obtain ⟨σ,d,ht⟩ := h
  have hv := le_antisymm (he.symm.trans_le (signed_upper σ d hc ht)) benchmark_le_R
  exact ⟨hv,(signed_equality σ d hc ht).mp (he.trans hv)⟩

theorem value_iff :
    R 7 = 4 / 3 + 1 / √3 ↔
      ∃ x : Fin 7 → V3, maxSignedSum x ≤ 1 ∧ normSum x = R 7 ∧ Carries x := by
  constructor
  · intro he
    exact ⟨witness,witness_cap.le,witness_length.trans (benchmark_eq.trans he.symm),witness_carries⟩
  · rintro ⟨x,hc,he,h⟩
    exact (winning_optimizer hc he h).1.trans benchmark_eq

theorem classification_iff :
    (R 7 = 4 / 3 + 1 / √3 ∧
      ∀ x : Fin 7 → V3, maxSignedSum x ≤ 1 → (normSum x = R 7 ↔ Rotated x witness)) ↔
    (∀ x : Fin 7 → V3, maxSignedSum x = 1 → normSum x = R 7 → Carries x) := by
  constructor
  · rintro ⟨_,h⟩ x hc he
    exact orbit_carries ((h x hc.le).mp he)
  · intro h
    obtain ⟨y,hy,he⟩ := (isGreatest_R 7).1
    have hr := (winning_optimizer hy he (h y (optimizer_cap hy he) he)).1
    refine ⟨hr.trans benchmark_eq,fun x hc => ⟨fun hx => ?_,fun hx => (orbit_length hx).trans hr.symm⟩⟩
    exact (winning_optimizer hc hx (h x (optimizer_cap hc hx) hx)).2

theorem outside_iff :
    (∀ x : Fin 7 → V3, maxSignedSum x = 1 → normSum x = R 7 → Carries x) ↔
    (∀ x : Fin 7 → V3, maxSignedSum x = 1 → ¬ Carries x → normSum x < R 7) := by
  constructor
  · intro h x hc hn
    have hle : normSum x ≤ R 7 := (isGreatest_R 7).2 ⟨x,hc.le,rfl⟩
    exact lt_of_le_of_ne hle fun he => hn (h x hc he)
  · intro h x hc he
    by_contra hn
    exact (h x hc hn).ne he

end

end QubitSettings.Seven.Census.CubeWinner
