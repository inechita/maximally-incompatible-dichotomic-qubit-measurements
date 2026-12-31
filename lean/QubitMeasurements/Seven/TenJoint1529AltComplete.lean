import QubitMeasurements.Seven.TenJoint1529AltLeftComplete
import QubitMeasurements.Seven.TenJoint1529AltRightComplete

/-! The two marked cores use the very same native coefficients.
A tie leaves a nonnegative residual and is covered by either branch. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt

open Thirteen.SixContacts

theorem strict1529 : Nine.Canonical (· < benchmark) 565148979971411 := by
  intro x hc he
  rw [← binding] at he
  let y := Transport.switch key.σ key.d x
  have h := Transport.switch_related key.σ key.d x
  have hy : Transport.Exact y (Interpolation.retained 1 874257) :=
    (Transport.exact_switch_iff key.σ key.d x (Interpolation.retained 1 874257)).mpr he
  obtain ⟨w,hw,all⟩ := simultaneous (h.cap.trans_le hc) hy
  rw [← h.length]
  change normSum y < benchmark
  rcases le_total (w 8) (w 0) with hL | hR
  · rw [← (Transport.switch_related Left.orientation.σ Left.orientation.d y).length]
    exact Left.moveWeight hw (all _ _ Left.signs) hL Left.ready
  · rw [← (Transport.switch_related Right.orientation.σ Right.orientation.d y).length]
    exact Right.moveWeight hw (all _ _ Right.signs) hR Right.ready

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed1529 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 565148979971411))) :
    normSum x < benchmark :=
  Nine.signed strict1529 σ d hc he

theorem ratio1529 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 565148979971411))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio strict1529 σ d hx he

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt
