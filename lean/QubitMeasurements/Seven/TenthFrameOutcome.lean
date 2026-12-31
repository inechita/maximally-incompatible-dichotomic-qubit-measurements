import QubitMeasurements.Seven.TenthFrameModel

/-! All real roots of each actual expansion inherit the same oriented heights. A surviving tie must pass both the directional test and the diagonal cut. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}


variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

def HeightImage (y : Fin 7 → V3) (L : ℝ) : Prop :=
  CompleteImage y L ∧ (∃! v, HeightList y v) ∧
  ∀ v, Expansion y v → ∀ r, Root v r →
    HeightInterval r v ∧ v 9 < v 2 ∧ -oriented y 2 > oriented y 0 ∧
    centerProduct r v = -(oriented y 0 * oriented y 1) ∧
    (L = R 7 → Screen r v ∧ ¬ Central r v ∧ OutsideCut r) ∧
    (¬ OutsideCut r → L < R 7)

theorem CompleteImage.heights {y : Fin 7 → V3} {L : ℝ} (hc : CompleteImage y L) :
    HeightImage y L := by
  obtain ⟨v,h⟩ := hc.1
  refine ⟨hc,(h.signed_lift h.root).2.1,?_⟩
  intro a ha r hr
  obtain ⟨hi,_,hp,he⟩ := ha.signed_lift hr
  obtain ⟨hl,ht,_⟩ := (hc.2 a ha r).2 hr
  have eq : normSum y = L := (ha.root_score hr).symm.trans hl
  refine ⟨hi,ha.separation_pos,hp,he,?_,fun hm => eq.symm.trans_lt (ha.exclude_cut hr hm)⟩
  intro ho
  exact ⟨(ht ho).1,(ht ho).2,ha.outside_cut hr (eq.trans ho)⟩

theorem heights1344 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 9800967508780394539))) :
    HeightImage (bring σ d x) (normSum x) :=
  (roots1344 σ d hc he).heights

theorem heights1344_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 9800967508780394539))) :
    HeightImage (bring σ d (Rectangle.normalize x)) (normSum x / maxSignedSum x) :=
  (roots1344_ratio σ d hx he).heights

theorem cut1344 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 9800967508780394539)))
    (hv : Expansion (bring σ d x) w) {r : Fin 7 → ℝ} (hr : Root w r)
    (ht : ¬ OutsideCut r) : normSum x < R 7 := by
  rw [← (identify1344 σ d hc he).1]
  exact hv.exclude_cut hr ht

theorem cut1344_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 9800967508780394539)))
    (hv : Expansion (bring σ d (Rectangle.normalize x)) w)
    {r : Fin 7 → ℝ} (hr : Root w r) (ht : ¬ OutsideCut r) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,he',hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (cut1344 σ d hc he' hv hr ht)

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
