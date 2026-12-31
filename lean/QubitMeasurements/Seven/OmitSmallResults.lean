import QubitMeasurements.Seven.OmitConfined

/-! Close the entire small-deficit region for the signed orbit of (13,50). The two larger intervals remain necessary alternatives. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

theorem small_score (hi : Omissions.Input x) (hd : D x ≤ 3/1000) :
    normSum x < benchmark := by
  by_contra! hn
  exact Zone.impossible ⟨hi,hn,hd⟩

theorem remaining_score (hi : Omissions.Input x) (hs : RemainingSmall x) :
    normSum x < benchmark ∧ normSum x < R 7 := by
  have hd := hs.2.1.1
  rw [total_paid] at hd
  have h := small_score hi hd
  exact ⟨h,h.trans_le benchmark_le_R⟩

theorem signed_small50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 60132840471)))
    (hd : D (show50 σ d x) ≤ 3/1000) :
    normSum x < benchmark ∧ normSum x < R 7 := by
  obtain ⟨hn,hi⟩ := identify50 σ d hc he
  have h := small_score hi hd
  rw [hn] at h
  exact ⟨h,h.trans_le benchmark_le_R⟩

theorem ratio_small50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 60132840471)))
    (hd : D (show50 σ d (unitCap x)) ≤ 3/1000) :
    normSum x / maxSignedSum x < benchmark ∧ normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := normal_form hx he
  rw [← hl]
  exact signed_small50 σ d hc ht hd

theorem alternatives (hi : Omissions.Input x) (hl : benchmark ≤ normSum x) :
    Narrow (fun i => ‖x i‖) (omissions x) ∨ Wide (fun i => ‖x i‖) (omissions x) := by
  have hd : 3/1000 < D x := lt_of_not_ge fun he => (small_score hi he).not_ge hl
  apply (large_iff _ _).mp
  exact ⟨by rwa [total_paid], (project_iff _ _).mp ⟨_,_,_,_,reduce hi hl⟩⟩

theorem competitive_large50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 60132840471)))
    (hl : benchmark ≤ normSum x / maxSignedSum x) :
    let z := show50 σ d (unitCap x)
    normSum z = normSum x / maxSignedSum x ∧ Omissions.Input z ∧ Band z ∧
      (Narrow (fun i => ‖z i‖) (omissions z) ∨ Wide (fun i => ‖z i‖) (omissions z)) := by
  obtain ⟨hn,hi,hb,_⟩ := competitive50 σ d hx he hl
  exact ⟨hn,hi,hb,alternatives hi (hl.trans_eq hn.symm)⟩

end

end QubitSettings.Seven.Census.Thirteen.Omissions
