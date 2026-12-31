import QubitMeasurements.Seven.OmitInterior

/-! The signed key reduces to a residual band. No infeasibility or full case exclusion is asserted. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def Band (z : Fin 7 → V3) : Prop :=
  1/10000000 < D z ∧ D z < 149/10000 ∧ S z < 153/1000 ∧
  (3/1000 < D z ∨ ‖z 0‖ < 1/5 ∨ ‖z 1‖ < 1/5 ∨ ‖z 2‖ < 1/5)

def Survives (s : ℝ) : Prop :=
  ∃ z : Fin 7 → V3, normSum z = s ∧ Omissions.Input z ∧ Band z ∧
    Trial (fun i => ‖z i‖) (omissions z) (matched z) (shared z) (pairs z) (‖common z‖^2)

theorem necessary {z : Fin 7 → V3} (h : Omissions.Input z) (hl : benchmark ≤ normSum z) :
    Band z := by
  have hh := reduce h hl
  have ha := hh.alternative
  have hb := hh.lower
  have hc := hh.upper
  rw [total_paid] at ha hb hc
  exact ⟨hb,hc,hh.small,ha⟩

theorem outside_band {z : Fin 7 → V3} (h : Omissions.Input z) (hb : ¬ Band z) :
    normSum z < benchmark := lt_of_not_ge (hb ∘ necessary h)

theorem signed50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 60132840471))) :
    normSum x < benchmark ∨ Survives (normSum x) := by
  obtain ⟨z,hz,h⟩ := case50 σ d x hc he
  rcases lt_or_ge (normSum x) benchmark with hl|hl
  · exact .inl hl
  · have ht : benchmark ≤ normSum z := hz.symm ▸ hl
    exact .inr ⟨z,hz,h,necessary h ht,reduce h ht⟩

theorem ratio50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 60132840471))) :
    normSum x / maxSignedSum x < benchmark ∨ Survives (normSum x / maxSignedSum x) := by
  obtain ⟨y,hc,ht,hl⟩ := rescale hx he
  rw [← hl]
  exact signed50 σ d hc ht

theorem optimizer50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 60132840471)))
    (hl : normSum x / maxSignedSum x = R 7) : Survives (R 7) := by
  have ht := ratio50 σ d hx he
  rw [hl] at ht
  exact ht.resolve_left (not_lt.mpr benchmark_le_R)

end

end QubitSettings.Seven.Census.Thirteen.Omissions
