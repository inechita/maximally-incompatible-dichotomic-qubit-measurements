import QubitMeasurements.Seven.TriplePairSecondFan

/-! Specialize each ten-generator root to its exact missing coordinate. Both score comparisons are strict for all signed permutations. -/

namespace QubitSettings.Seven.Census.Thirteen.TriplePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4 Interpolation
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}


theorem start {B : Fan} (h : Expansion x w) (p : Fin 10 → Fin 11)
    (hk : ∀ f : Fin 11 → ℝ, (∑ a, w a * f a) = ∑ i, w (p i) * f (p i))
    (he : ∀ i a, (B i).coeff a = if a = p i then 64 else 0)
    (hz : ∀ i, (B i).lower = 0) (hc : Covered B) : normSum x < benchmark := by
  apply hc h
  · refine ⟨fun i => w (p i) / 64,fun i => div_nonneg (h.pos _) (by norm_num),?_⟩
    intro f
    rw [hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Node.eval
    rw [Finset.sum_eq_single (p i)]
    · rw [he,if_pos rfl]
      push_cast
      ring
    · intro a _ ha
      rw [he,if_neg ha,Int.cast_zero,zero_mul]
    · simp
  intro i
  apply free_node (hz i)
  intro a
  rw [he]
  split <;> norm_num

theorem Expansion.strict538 (h : Expansion x w) (hz : w 10 = 0) :
    normSum x < benchmark := by
  let p : Fin 10 → Fin 11 := ![0,1,2,3,4,5,6,7,8,9]
  have he : ∀ i a, (base538 i).coeff a = if a = p i then 64 else 0 := by
    unfold p
    decide +kernel
  refine start h p ?_ he (by decide +kernel) covers_base538
  intro f
  simp [AxialPair.sum11,Rectangle.sum10,p,hz]

theorem Expansion.strict675 (h : Expansion x w) (hz : w 6 = 0) :
    normSum x < benchmark := by
  let p : Fin 10 → Fin 11 := ![0,1,2,3,4,5,7,8,9,10]
  have he : ∀ i a, (base675 i).coeff a = if a = p i then 64 else 0 := by
    unfold p
    decide +kernel
  refine start h p ?_ he (by decide +kernel) covers_base675
  intro f
  simp [AxialPair.sum11,Rectangle.sum10,p,hz]

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark538 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1125927020142647))) :
    normSum x < benchmark := by
  obtain ⟨w,h,hz⟩ := expand538 σ d hc he
  rw [← (identify538 σ d hc he).1]
  exact h.strict538 hz

theorem benchmark538_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 1125927020142647))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark538 σ d hc ht)

theorem exclude538 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1125927020142647))) :
    normSum x < R 7 := (benchmark538 σ d hc he).trans_le benchmark_le_R

theorem exclude538_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 1125927020142647))) :
    normSum x / maxSignedSum x < R 7 :=
  (benchmark538_ratio σ d hx he).trans_le benchmark_le_R

theorem benchmark675 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 18014422140199655))) :
    normSum x < benchmark := by
  obtain ⟨w,h,hz⟩ := expand675 σ d hc he
  rw [← (identify675 σ d hc he).1]
  exact h.strict675 hz

theorem benchmark675_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 18014422140199655))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark675 σ d hc ht)

theorem exclude675 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 18014422140199655))) :
    normSum x < R 7 := (benchmark675 σ d hc he).trans_le benchmark_le_R

theorem exclude675_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 18014422140199655))) :
    normSum x / maxSignedSum x < R 7 :=
  (benchmark675_ratio σ d hx he).trans_le benchmark_le_R

end

end QubitSettings.Seven.Census.Thirteen.TriplePair
