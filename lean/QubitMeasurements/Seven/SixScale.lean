import QubitMeasurements.Seven.SixThreshold

/-! Recover the homogeneous ratio with the contacts taken at the
actual cap. Only the zero tuple requires an exception. -/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

noncomputable section

def AtMax (x : Fin 7 → V3) (S : Finset (Fin 64)) : Prop :=
  ∀ t, ‖∑ i, Slack.word t i • x i‖ = maxSignedSum x ↔ t ∈ S

theorem cap_pos {x : Fin 7 → V3} (h : x ≠ 0) : 0 < maxSignedSum x := by
  have hc := maxSignedSum_le_iff.mp (le_refl (maxSignedSum x))
  by_contra! hn
  exact h (funext fun i => norm_le_zero_iff.mp ((norm_le_of_feasible hc i).trans hn))

theorem rescale {x : Fin 7 → V3} {S : Finset (Fin 64)}
    (hx : x ≠ 0) (he : AtMax x S) :
    ∃ y : Fin 7 → V3, maxSignedSum y ≤ 1 ∧ Transport.Exact y S ∧
      normSum y = normSum x / maxSignedSum x := by
  let M := maxSignedSum x
  have hm : 0 < M := cap_pos hx
  let y := fun i => M⁻¹ • x i
  have h (s : Fin 7 → ℤˣ) : ‖∑ i, s i • y i‖ = ‖∑ i, s i • x i‖ / M := by
    have hz (i : Fin 7) : s i • y i = M⁻¹ • (s i • x i) := by
      simp only [y, Units.smul_def, smul_comm (s i : ℤ) (M⁻¹)]
    simp_rw [hz]
    rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le),
      div_eq_inv_mul]
  refine ⟨y, maxSignedSum_le_iff.mpr ?_, ?_, ?_⟩
  · intro s
    rw [h, div_le_one hm]
    exact maxSignedSum_le_iff.mp le_rfl s
  · intro t
    rw [← he t]
    unfold Slack.deficit
    rw [sub_eq_zero, eq_comm, sq_eq_one_iff]
    have hn := norm_nonneg (∑ i, Slack.word t i • y i)
    rw [or_iff_left (by linarith), h, div_eq_one_iff_eq hm.ne']
  · change normSum y = normSum x / M
    simp only [normSum, y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le),
      ← Finset.mul_sum, div_eq_inv_mul]

theorem Case.ratio {k : ℕ} (h : Case k) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack k))) :
    normSum x / maxSignedSum x < 9553 / 5000 := by
  obtain ⟨y,hc,ht,hl⟩ := rescale hx he
  rw [← hl]
  exact h.threshold σ d hc ht

theorem ratio13 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 16106430695))) :
    normSum x / maxSignedSum x < 9553 / 5000 := case13.ratio σ d hx he

end

end QubitSettings.Seven.Census.Thirteen.SixContacts
