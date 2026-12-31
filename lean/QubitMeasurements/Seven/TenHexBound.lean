import QubitMeasurements.Seven.TenHexRays
import QubitMeasurements.Seven.TenDispTest
import QubitMeasurements.Seven.NineGroupsLift
import QubitMeasurements.Seven.A4Box

/-! The seven-vector variance bound follows on each native cone from
the same positive-semidefinite payment on the incident coordinates. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Allocation

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.A4
open Displacement (Site)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 1700000

variable {n m : ℕ} {a : Fin 11} {f : Thirteen.Family n a m}
  {x : Fin 7 → V} {B : Data n}

theorem budget_switch (p : Place) (x : Fin 7 → V) :
    originalBudget (Transport.switch p.σ p.d x) = originalBudget x := by
  have h := (Transport.switch_related p.σ p.d x).length
  rw [originalBudget,originalBudget,h]
  simp only [Transport.switch,norm_units_zsmul]
  rw [Equiv.sum_comp p.σ (fun i => ‖x i‖^2)]

theorem from_payments (hr : Reads B f) (hb : ∀ j, 0 ≤ B.credit j)
    {p : Fin n → Payment} (hp : ∀ j, Valid (p j) B {j} 0)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Interpolation.retained a m)) :
    0 ≤ originalBudget x := by
  obtain ⟨w,hw⟩ := hr.expand hc he
  obtain ⟨u,hu⟩ := directions_exist x
  refine le_trans ?_ (hw.frame hu)
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => mul_nonneg (hw.pos j) ?_)
  have h : 0 ≤ free B u j := by simpa using paid (hp j) hw hu
  have hv : 0 ≤ (B.credit j : ℝ) := by exact_mod_cast hb j
  unfold free at h
  linarith only [h,hv]

def BudgetAt (d : Site) : Prop :=
  ∀ {x : Fin 7 → V}, maxSignedSum x ≤ 1 → Transport.Exact x d.S → 0 ≤ originalBudget x

theorem at_site (hr : Reads B f) (hb : ∀ j, 0 ≤ B.credit j)
    {p : Fin n → Payment} (hp : ∀ j, Valid (p j) B {j} 0)
    (k : Place) {d : Site}
    (hk : Transport.mask k.σ k.d (Interpolation.retained a m) = unpack d.key) :
    BudgetAt d := by
  intro y hc he
  obtain ⟨x,rfl⟩ := Transport.switch_surjective d.place.σ d.place.d y
  rw [budget_switch]
  have hx := (Transport.switch_related d.place.σ d.place.d x).cap.symm.trans_le hc
  rw [Transport.exact_switch_iff,d.binding,← hk,← Transport.exact_switch_iff] at he
  rw [← budget_switch k]
  exact from_payments hr hb hp ((Transport.switch_related k.σ k.d x).cap.trans_le hx) he

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Allocation
