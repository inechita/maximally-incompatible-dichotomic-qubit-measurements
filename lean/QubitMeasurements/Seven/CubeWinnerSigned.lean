import QubitMeasurements.Seven.CubeWinnerOrbit

/-! The winning key on every signed copy. Inclusion suffices, and equality recovers the same exact mask. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem pull {S : Finset (Fin 64)} (h : TightOn x (Transport.mask σ d S)) :
    TightOn (Transport.switch σ d x) S := by
  intro i hi
  rw [Transport.deficit_eq (O := LinearIsometryEquiv.refl ℝ _) (σ := σ) (d := d)
    (x := Transport.switch σ d x) (y := x) (fun _ => rfl)]
  exact h _ ((Transport.mem_mask σ d S i).mpr hi)

theorem identify (hc : maxSignedSum x ≤ 1)
    (ht : TightOn x (Transport.mask σ d (unpack key))) :
    ∃ y, Related y x ∧ Input y := by
  let z := Transport.switch σ d x
  have hz : TightOn z (Transport.mask canonical.σ canonical.d face) := by
    rw [key_binding]
    exact pull σ d ht
  have hr := compose (Transport.switch_related canonical.σ canonical.d z)
    (Transport.switch_related σ d x)
  exact ⟨_,hr,hr.cap.trans_le hc,pull canonical.σ canonical.d hz⟩

theorem signed_upper (hc : maxSignedSum x ≤ 1)
    (ht : TightOn x (Transport.mask σ d (unpack 615305063778353427))) :
    normSum x ≤ benchmark := by
  obtain ⟨y,hr,hy⟩ := identify σ d hc ht
  exact hr.length.symm.trans_le hy.upper

theorem signed_equality (hc : maxSignedSum x ≤ 1)
    (ht : TightOn x (Transport.mask σ d (unpack 615305063778353427))) :
    normSum x = benchmark ↔ Rotated x witness := by
  refine ⟨fun he => ?_,orbit_length⟩
  obtain ⟨y,hr,hy⟩ := identify σ d hc ht
  exact related_iff_rotated.mp (compose hr.symm (hy.rigid (hr.length.trans he)))

theorem witness_exact : Transport.Exact witness (Transport.mask physical.σ physical.d face) := by
  intro i
  rw [cube_binding,← contact_iff]
  unfold Slack.deficit
  rw [sub_eq_zero,eq_comm,sq_eq_one_iff]
  exact or_iff_left (by have hm := norm_nonneg (∑ j, Slack.word i j • witness j); linarith)

theorem orbit_exact (h : Rotated x witness) :
    ∃ (τ : Equiv.Perm (Fin 7)) (e : Fin 7 → ℤˣ), Transport.Exact x (Transport.mask τ e (unpack key)) := by
  let z := Transport.switch physical.σ physical.d witness
  have hz : Transport.Exact z face := (Transport.exact_switch_iff _ _ _ _).mpr witness_exact
  obtain ⟨y,hy⟩ := Transport.switch_surjective canonical.σ canonical.d z
  have he : Transport.Exact y (unpack key) := by
    rw [← key_binding,← Transport.exact_switch_iff,hy]
    exact hz
  have hzy : Related z y := by
    rw [← hy]
    exact Transport.switch_related _ _ _
  have hr := compose (compose hzy.symm (Transport.switch_related physical.σ physical.d witness))
    (related_iff_rotated.mpr h).symm
  obtain ⟨O,τ,e,hO⟩ := hr
  exact ⟨τ,e,(Transport.exact_iff hO (unpack key)).mp he⟩

theorem signed_exact (hc : maxSignedSum x ≤ 1)
    (ht : TightOn x (Transport.mask σ d (unpack key))) (he : normSum x = benchmark) :
    Transport.Exact x (Transport.mask σ d (unpack key)) := by
  obtain ⟨τ,e,ha⟩ := orbit_exact ((signed_equality σ d hc ht).mp he)
  have hs : Transport.mask σ d (unpack key) ⊆ Transport.mask τ e (unpack key) :=
    fun i hi => (ha i).mp (ht i hi)
  rwa [Finset.eq_of_subset_of_card_le hs (by rw [Transport.card_mask,Transport.card_mask])]

end

end QubitSettings.Seven.Census.CubeWinner
