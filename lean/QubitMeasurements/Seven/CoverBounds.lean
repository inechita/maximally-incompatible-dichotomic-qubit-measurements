import QubitMeasurements.Seven.CoverGlobal

/-! Return from the scalar contradiction to the real signed tuples. No extremality or stationarity is required. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

theorem input_lt {z : Fin 7 → V3} (h : Doubled.Input z) : normSum z < cut := by
  by_contra! hl
  exact no_trial _ _ _ (to_chart h hl).trial

theorem Admits.inclusion {k : ℕ} (h : Admits k) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : ∀ t ∈ Transport.mask σ d (unpack k), Slack.deficit x t = 0) :
    normSum x < 47767 / 25000 := by
  obtain ⟨z,hz,hi⟩ := h σ d x hc he
  rw [← hz]
  exact input_lt hi

theorem Admits.strict {k : ℕ} (h : Admits k) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k))) :
    normSum x < R 7 :=
  (h.inclusion σ d hc (fun t ht => (he t).mpr ht)).trans
    (A4.benchmark_lower.trans_le benchmark_le_R)

theorem Admits.ratio {k : ℕ} (h : Admits k) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack k))) :
    normSum x / maxSignedSum x < 47767 / 25000 := by
  obtain ⟨y,hc,ht,hl⟩ := rescale hx he
  rw [← hl]
  exact h.inclusion σ d hc (fun t h' => (ht t).mpr h')

theorem strict35 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 27413992263))) :
    normSum x < R 7 := case35.strict σ d hc he

theorem ratio35 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 27413992263))) :
    normSum x / maxSignedSum x < 47767 / 25000 := case35.ratio σ d hx he

theorem strict280 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5239879106983))) :
    normSum x < R 7 := case280.strict σ d hc he

theorem ratio280 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d (unpack 5239879106983))) :
    normSum x / maxSignedSum x < 47767 / 25000 := case280.ratio σ d hx he

end

end QubitSettings.Seven.Census.Thirteen.Doubled
