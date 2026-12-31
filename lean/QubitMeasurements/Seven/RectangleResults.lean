import QubitMeasurements.Seven.RectangleCutoff

/-! Signed reduction for (13,59). A surviving optimizer must satisfy every displayed residual constraint. This does not prove that the residual is empty. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Omissions

structure Residual (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  input : Input x w
  gram : Gram x w
  projection : Projection x w
  hinge : Hinge x w
  high : 12987/12500*gap x < pairSum x
  weighted : surplus x w ≤ 0
  deletion : ∀ r : ℝ, 0 ≤ r → pairSum x ≤ (1+r)*gap x →
    15*benchmark^2 ≤ (18+6*r+13*r^2)*(3-2*pathCharge w)
  charged : 2*pathCharge w ≤ Twin.allowance (merge x)
  normals : ∃ l m, Balance x l m

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.residual (h : Input x w) (ho : normSum x = R 7) : Residual x w := by
  obtain ⟨_,hs,hd⟩ := h.obligations (benchmark_le_R.trans_eq ho.symm)
  refine ⟨h,h.gram,h.project,h.hinge ho,?_,hs,hd,h.compensation,h.balance ho⟩
  exact lt_of_not_ge fun hf => (h.cutoff hf).not_ge (benchmark_le_R.trans_eq ho.symm)

def Rejected (x : Fin 7 → V3) : Prop :=
  pairSum x ≤ 12987/12500*gap x ∨
  ∃ w, Input x w ∧ (Cleared x w ∨ ¬ Hinge x w)

theorem Input.rejected (h : Input x w) (hr : Rejected x) : normSum x < R 7 := by
  rcases hr with hl | ⟨v,hv,ht | hn⟩
  · exact (h.cutoff hl).trans_le benchmark_le_R
  · exact (hv.cleared ht).trans_le benchmark_le_R
  · exact lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.cap,rfl⟩) (fun ho => hn (hv.hinge ho))

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem strict59_on (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611)))
    (hr : Rejected (bring σ d x)) : normSum x < R 7 := by
  obtain ⟨hn,w,hw⟩ := identify59 σ d hc he
  exact hn.symm.trans_lt (hw.rejected hr)

theorem ratio59_on (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611)))
    (hr : Rejected (bring σ d (normalize x))) : normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := normalize_spec hx he
  rw [← hl]
  exact strict59_on σ d hc ht hr

theorem reduction59 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611)))
    (ho : normSum x = R 7) :
    (∃ w, Residual (bring σ d x) w) ∧
      ∀ w, Input (bring σ d x) w → Residual (bring σ d x) w := by
  obtain ⟨hn,v,hv⟩ := identify59 σ d hc he
  exact ⟨⟨v,hv.residual (hn.trans ho)⟩,fun _ hw => hw.residual (hn.trans ho)⟩

theorem reduction_ratio59 (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611)))
    (ho : normSum x / maxSignedSum x = R 7) :
    (∃ w, Residual (bring σ d (normalize x)) w) ∧
      ∀ w, Input (bring σ d (normalize x)) w → Residual (bring σ d (normalize x)) w := by
  obtain ⟨hn,v,hv⟩ := homogeneous59 σ d hx he
  exact ⟨⟨v,hv.residual (hn.trans ho)⟩,fun _ hw => hw.residual (hn.trans ho)⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
