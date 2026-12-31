import QubitMeasurements.Seven.SixScalar

/-! The six-contact obstruction with both frame bounds explicit.
No stationarity or maximality is assumed in the strict comparison. -/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

noncomputable section

theorem six_contacts {z : Fin 7 → V3} (hc : maxSignedSum z ≤ 1) (ht : Six z)
    (hf : Bound z) (hm : Bound (merge z)) : normSum z < 9553 / 5000 := by
  by_contra! h
  obtain ⟨hs,hl,hu⟩ := limits hf h
  have he := (planar hc ht).loss (hs 0).1 (hs 1).1 (hs 2).1
  let T := ‖z 2‖ + ‖z 3‖ + ‖z 4‖ + ‖z 5‖ + ‖z 6‖
  let E := ‖z 2‖^2 + ‖z 3‖^2 + ‖z 4‖^2 + ‖z 5‖^2 + ‖z 6‖^2
  have hv : (T - ‖z 2‖) ^ 2 ≤ 4 * (E - ‖z 2‖ ^ 2) := by
    unfold T E
    linarith only [four ‖z 3‖ ‖z 4‖ ‖z 5‖ ‖z 6‖]
  have hb : ‖z 0 - z 1‖ ^ 2 + E + 2 / 3 * (‖z 0 - z 1‖ + T) ^ 2 ≤ 3 := by
    simpa [Bound, merge, normSum, Fin.sum_univ_succ, add_assoc, E, T] using hm
  have eq : normSum z = ‖z 0‖ + ‖z 1‖ + T := by
    simp [normSum, Fin.sum_univ_succ, add_assoc, T]
  rw [eq] at h
  exact (scalar hl.le hu.le (norm_nonneg _) (norm_nonneg _) (hs 2).2.le he hv hb).not_ge h

theorem Case.threshold {k : ℕ} (h : Case k) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k))) :
    normSum x < 9553 / 5000 := by
  obtain ⟨z,hz,hi⟩ := h σ d x hc he
  rw [← hz]
  exact six_contacts hi.cap hi.contact hi.full hi.short

theorem Case.strict {k : ℕ} (h : Case k) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k))) :
    normSum x < R 7 :=
  (h.threshold σ d hc he).trans (((by norm_num : (9553 : ℝ) / 5000 < 47767 / 25000).trans
    A4.benchmark_lower).trans_le benchmark_le_R)

theorem strict13 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 16106430695))) :
    normSum x < R 7 := case13.strict σ d hc he

theorem strict19 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 16240368907))) :
    normSum x < R 7 := case19.strict σ d hc he

theorem strict601 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 2674055228534835))) :
    normSum x < R 7 := case601.strict σ d hc he

end

end QubitSettings.Seven.Census.Thirteen.SixContacts
