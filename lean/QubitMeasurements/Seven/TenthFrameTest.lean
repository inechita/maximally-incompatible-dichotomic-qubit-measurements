import QubitMeasurements.Seven.TenthFrameBound

/-! All signed copies and all real roots in the normalized and homogeneous formulations. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

/-- For every expansion, the trace and six linear minors capture exactly the squared
lengths, and the root score equals the original score. -/
def CompleteImage (y : Fin 7 → V3) (L : ℝ) : Prop :=
  (∃ w, Expansion y w) ∧
  ∀ w, Expansion y w → ∀ r, (Root w r ↔ r = fun i => ‖y i‖^2) ∧
    (Root w r → (∑ i, Real.sqrt (r i)) = L ∧ (L = R 7 → Screen r w ∧ ¬ Central r w) ∧
      ((¬ Screen r w ∨ Central r w) → L < R 7))

theorem Expansion.complete (h : Expansion x w) {L : ℝ} (hs : normSum x = L) :
    CompleteImage x L := by
  refine ⟨⟨w,h⟩,?_⟩
  intro v k r
  refine ⟨k.root_iff,fun hr => ?_⟩
  refine ⟨(k.root_score hr).trans hs,?_,?_⟩
  · intro he
    have hf := k.root_screen hr (hs.trans he)
    exact ⟨hf,k.outside hr hf⟩
  intro hf
  rcases hf with hf | hf
  · exact hs.symm.trans_lt (k.exclude_of_fail hr hf)
  exact hs.symm.trans_lt (k.central_exclude hr hf)

theorem roots1344 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 9800967508780394539))) :
    CompleteImage (bring σ d x) (normSum x) := by
  obtain ⟨w,h⟩ := expand1344 σ d hc he
  exact h.complete (identify1344 σ d hc he).1

theorem roots1344_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 9800967508780394539))) :
    CompleteImage (bring σ d (Rectangle.normalize x)) (normSum x / maxSignedSum x) := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  rw [← hl]
  exact roots1344 σ d hc ht

/-- A single unfavorable root suffices. This predicate tests actual expansions only. -/
def Reject (y : Fin 7 → V3) : Prop :=
  ∃ w r, Expansion y w ∧ Root w r ∧ (¬ Screen r w ∨ Central r w)

theorem CompleteImage.strict {y : Fin 7 → V3} {L : ℝ} (h : CompleteImage y L)
    (hf : Reject y) : L < R 7 := by
  obtain ⟨v,r,k,hr,hs⟩ := hf
  exact ((h.2 v k r).2 hr).2.2 hs

theorem tested1344 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 9800967508780394539)))
    (hf : Reject (bring σ d x)) : normSum x < R 7 :=
  (roots1344 σ d hc he).strict hf

theorem tested1344_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 9800967508780394539)))
    (hf : Reject (bring σ d (Rectangle.normalize x))) :
    normSum x / maxSignedSum x < R 7 :=
  (roots1344_ratio σ d hx he).strict hf

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
