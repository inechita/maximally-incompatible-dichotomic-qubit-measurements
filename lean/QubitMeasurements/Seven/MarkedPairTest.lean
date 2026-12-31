import QubitMeasurements.Seven.MarkedPairBound

/-! All signed copies and all real roots in the normalized and homogeneous formulations. -/

namespace QubitSettings.Seven.Census.Thirteen.MarkedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark0812 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 72413840100442343))) :
    normSum x < benchmark := by
  obtain ⟨w,h⟩ := expand0812 σ d hc he
  rw [← (identify0812 σ d hc he).1]
  exact h.strict_score

theorem benchmark0812_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 72413840100442343))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark0812 σ d hc ht)

theorem exclude0812 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 72413840100442343))) :
    normSum x < R 7 := (benchmark0812 σ d hc he).trans_le benchmark_le_R

theorem exclude0812_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 72413840100442343))) :
    normSum x / maxSignedSum x < R 7 :=
  (benchmark0812_ratio σ d hx he).trans_le benchmark_le_R

/-- For every expansion, the trace and six linear minors capture exactly the squared
lengths, and the root score equals the original score. -/
def CompleteImage (y : Fin 7 → V3) (L : ℝ) : Prop :=
  (∃! w, Expansion y w) ∧
  ∀ w, Expansion y w → ∀ r, (Root w r ↔ r = fun i => ‖y i‖^2) ∧
    (Root w r → (∑ i, Real.sqrt (r i)) = L ∧ (∑ i, Real.sqrt (r i)) < R 7)

theorem Expansion.complete (h : Expansion x w) {L : ℝ} (hs : normSum x = L) :
    CompleteImage x L := by
  refine ⟨⟨w,h,fun _ k => h.weights k⟩,?_⟩
  intro v k r
  refine ⟨k.root_iff,fun hr => ?_⟩
  exact ⟨(k.root_score hr).trans hs,(k.root_score hr).trans_lt h.exclude⟩

theorem roots0812 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 72413840100442343))) :
    CompleteImage (bring σ d x) (normSum x) := by
  obtain ⟨w,h⟩ := expand0812 σ d hc he
  exact h.complete (identify0812 σ d hc he).1

theorem roots0812_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 72413840100442343))) :
    CompleteImage (bring σ d (Rectangle.normalize x)) (normSum x / maxSignedSum x) := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  rw [← hl]
  exact roots0812 σ d hc ht

end

end QubitSettings.Seven.Census.Thirteen.MarkedPair
