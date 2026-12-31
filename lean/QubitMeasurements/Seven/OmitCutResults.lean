import QubitMeasurements.Seven.OmitCanonical

/-! The new strict inequalities have an explicit cutoff premise. The surviving SmallAxis range is open at the cutoff and closed at 3/1000. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

theorem signed_cut50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 60132840471)))
    (hd : D (show50 σ d x) ≤ 7/10000) :
    normSum x < benchmark ∧ normSum x < R 7 := by
  obtain ⟨hn,hi⟩ := identify50 σ d hc he
  have h := closed_end hi hd
  rw [hn] at h
  exact ⟨h,h.trans_le benchmark_le_R⟩

theorem ratio_cut50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 60132840471)))
    (hd : D (show50 σ d (unitCap x)) ≤ 7/10000) :
    normSum x / maxSignedSum x < benchmark ∧ normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := normal_form hx he
  rw [← hl]
  exact signed_cut50 σ d hc ht hd

def RemainingSmall (z : Fin 7 → V3) : Prop :=
  7/10000 < D z ∧ SmallAxis (fun i => ‖z i‖) (omissions z) ∧
    84/100*D z + 13/100*variance z + 64/100*spread z ≤ totalCharge z + 17*D z^2

theorem competitive50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 60132840471)))
    (hl : benchmark ≤ normSum x / maxSignedSum x) :
    let z := show50 σ d (unitCap x)
    normSum z = normSum x / maxSignedSum x ∧ Omissions.Input z ∧ Band z ∧
      ((Narrow (fun i => ‖z i‖) (omissions z) ∨ Wide (fun i => ‖z i‖) (omissions z)) ∨
        RemainingSmall z) := by
  obtain ⟨hc,ht,hs⟩ := normal_form hx he
  obtain ⟨hn,hi⟩ := identify50 σ d hc ht
  have hb := hl.trans_eq (hn.trans hs).symm
  refine ⟨hn.trans hs,hi,necessary hi hb,?_⟩
  rcases (parts _ _).mp ⟨_,_,_,_,reduce hi hb⟩ with h|h
  · exact .inl h
  · have hd := h.1
    rw [total_paid] at hd
    have hu : Zone (show50 σ d (unitCap x)) := ⟨hi,hb,hd⟩
    exact .inr ⟨hu.cut,h,hu.required⟩

end

end QubitSettings.Seven.Census.Thirteen.Omissions
