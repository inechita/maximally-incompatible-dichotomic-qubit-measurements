import QubitMeasurements.Seven.RectangleWindow

/-! Combine the vector and cell exclusions. The pullback is taken after normalization in the homogeneous statements. No coverage assumption is made. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def ClosedPart (x : Fin 7 → V3) : Prop :=
  Rejected x ∨ Region x ∨ Envelope x ∨ ∃ c e, accepts c e = true ∧ OnCell c x

theorem Input.closed_part (h : Input x w) (hr : ClosedPart x) : normSum x < R 7 := by
  rcases hr with hr | hr | hr | ⟨_,_,ok,hc⟩
  · exact h.rejected hr
  · exact (h.in_region hr).trans_le benchmark_le_R
  · exact (h.envelope hr).trans_le benchmark_le_R
  · exact h.cell_strict ok hc

def Remainder (s : State) : Prop :=
  Survives s ∧ 4*s.q*s.W*s.J < s.M*(s.J-s.W)^2 ∧
  (∀ v, 0 ≤ v → s.eval v ≤ 0 → s.loss v < 61/200) ∧
  (∀ c e, accepts c e = true → ¬ Covers c s)

theorem Input.remainder (h : Input x w) (ho : normSum x = R 7) :
    ¬ ClosedPart x ∧ ∃ l m, Balance x l m ∧ Remainder (projectState x w l m) ∧
      (projectState x w l m).score = R 7 := by
  obtain ⟨l,m,hb⟩ := h.balance ho
  obtain ⟨hs,he⟩ := h.project_survives ho hb
  obtain ⟨hw,hg,hr,_⟩ := hs
  refine ⟨fun hc => (h.closed_part hc).ne ho, l,m,hb,?_,he⟩
  exact ⟨(h.project_survives ho hb).1,(hw.basis hr).guard.2,
    fun _ hv ht => hg.loss_lt hw hr hv ht,fun _ _ ok hc => excludes_cell ok hc hw hr hg⟩

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem combined59 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611)))
    (ht : ClosedPart (bring σ d x)) : normSum x < R 7 := by
  obtain ⟨hn,w,hw⟩ := identify59 σ d hc he
  exact hn.symm.trans_lt (hw.closed_part ht)

theorem combined59_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611)))
    (ht : ClosedPart (bring σ d (normalize x))) : normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hn,w,hw⟩ := homogeneous59 σ d hx he
  exact hn.symm.trans_lt (hw.closed_part ht)

theorem patch59_signed (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611)))
    (ht : OnCell patch59 (bring σ d x)) : normSum x < R 7 :=
  combined59 σ d hc he (.inr (.inr (.inr ⟨_,_,patch_pass,ht⟩)))

theorem patch59_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611)))
    (ht : OnCell patch59 (bring σ d (normalize x))) : normSum x / maxSignedSum x < R 7 :=
  combined59_ratio σ d hx he (.inr (.inr (.inr ⟨_,_,patch_pass,ht⟩)))

def Outstanding (x : Fin 7 → V3) : Prop :=
  ¬ ClosedPart x ∧ ∃ w l m, Input x w ∧ Balance x l m ∧ Remainder (projectState x w l m) ∧
    (projectState x w l m).score = R 7

theorem outstanding59 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611)))
    (ho : normSum x = R 7) : Outstanding (bring σ d x) := by
  obtain ⟨hn,w,hw⟩ := identify59 σ d hc he
  obtain ⟨hr,l,m,hb,ht⟩ := hw.remainder (hn.trans ho)
  exact ⟨hr,w,l,m,hw,hb,ht⟩

theorem outstanding59_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611)))
    (ho : normSum x / maxSignedSum x = R 7) : Outstanding (bring σ d (normalize x)) := by
  obtain ⟨hc,ht,hl⟩ := normalize_spec hx he
  exact outstanding59 σ d hc ht (hl.trans ho)

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
