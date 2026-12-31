import QubitMeasurements.Seven.LossProof611B

/-! Signed forms of the strict comparison for key K3940679738733139. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem ready611 : Ready source611 Finset.univ := by
  refine exchange (C := {1,4}) (D := {2,3}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ready611A
  refine exchange (C := {1,8}) (D := {0,9}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact weaken ready611A (by decide +kernel)
  · exact ready611B

local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V3}
variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark611 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 3940679738733139))) :
    normSum x < benchmark :=
  marked_bound signs611 body611 ready611 key611 key_binding611 σ d hc he

theorem benchmark611_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 3940679738733139))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark611 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.Loss
