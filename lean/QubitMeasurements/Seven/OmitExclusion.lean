import QubitMeasurements.Seven.OmitSaturation

/-! The two former alternatives are impossible on actual inputs. The signed conclusions use the canonical pullback and impose no deficit or axis-length condition. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

theorem no_narrow (hi : Omissions.Input x) :
    ¬ Narrow (fun i => ‖x i‖) (omissions x) :=
  fun hn => (input_score hi).not_ge hn.2.2.2.2.score

theorem no_wide (hi : Omissions.Input x) :
    ¬ Wide (fun i => ‖x i‖) (omissions x) :=
  fun hw => (input_score hi).not_ge hw.2.2.2.2.score

theorem strict50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 60132840471))) :
    normSum x < benchmark ∧ normSum x < R 7 := by
  obtain ⟨hn,hi⟩ := identify50 σ d hc he
  have ht := hn.symm.trans_lt (input_score hi)
  exact ⟨ht,ht.trans_le benchmark_le_R⟩

theorem strict_ratio50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 60132840471))) :
    normSum x / maxSignedSum x < benchmark ∧ normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := normal_form hx he
  rw [← hl]
  exact strict50 σ d hc ht

theorem exclude50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (hs : normSum x / maxSignedSum x = R 7) :
    ¬ AtMax x (Transport.mask σ d (unpack 60132840471)) :=
  fun he => (strict_ratio50 σ d hx he).2.ne hs

end

end QubitSettings.Seven.Census.Thirteen.Omissions
