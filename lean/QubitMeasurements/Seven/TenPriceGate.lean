import QubitMeasurements.Seven.TenFlowChart
import QubitMeasurements.Seven.TenAngularBill

/-! Six native comparisons with exact transportation and no loss of ties.
The sign tests are applied to the same tuple as the optimizer conditions. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Prices

open Displacement Displacement.Double Hexagon
open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3200000

def Selected (d : Site) := d ∈ flowSites ∨ d = site1794 ∨ d = site2170
def Covered (k : ℕ) := ∃ d, Selected d ∧ d.key = k

def Angular (x : Fin 7 → V) : Prop :=
  Sector x ∧ Coupled x ∧ 2/5 < ‖centre x‖ ∧
  509/1000*‖centre x‖ < ‖axis x‖ ∧ ‖axis x‖ < 23/10*‖centre x‖ ∧
  (‖Y x‖^2 < 21/20*‖axis x‖^2 ∨ ‖C x‖^2 < 21/20*‖axis x‖^2) ∧
  8/7*‖axis x‖ < ‖x 4‖+‖x 5‖+‖x 6‖ ∧ 0 < angularBill x benchmark

/-- A real-valued test function for each placement. The equation
with the actual frame sum is part of the Flow type. -/
def Input (d : Site) (x : Fin 7 → V) (f : ℝ → ℝ) : Prop :=
  (d ∈ flowSites ∧ ∃ e : Flow (normSum x), Chart e d.S ∧
    e.toFrame.invoice benchmark ≤ 0 ∧ f = e.toFrame.invoice) ∨
  ((d = site1794 ∨ d = site2170) ∧ Angular x ∧ f = bill x)

variable {d : Site} {x : Fin 7 → V} {f : ℝ → ℝ}

theorem inputs (hd : Selected d) (h : Model d x) (hl : benchmark ≤ normSum x) :
    ∃ f, Input d x f := by
  rcases hd with hd|hd
  · obtain ⟨e,he⟩ := flow_chart hd h hl
    exact ⟨_,.inl ⟨hd,e,he,le_of_not_gt fun hh =>
      hl.not_gt ((he.1.comparison le_rfl).1.mp hh),rfl⟩⟩
  · have g := sector hd h hl
    exact ⟨_,.inr ⟨hd,⟨g,coupled hd h g.disk,radius_lower hd h hl,
      axis_lower hd h hl,axis_upper hd h hl,axis_split hd h hl,
      angular_tail hd h hl,angular_needed hd h hl⟩,rfl⟩⟩

theorem signs (h : Model d x) (hi : Input d x f) {w : ℝ} (hw : benchmark ≤ w) :
    (0 < f w ↔ normSum x < w) ∧ (0 = f w ↔ normSum x = w) ∧
    (0 ≤ f w ↔ normSum x ≤ w) := by
  rcases hi with ⟨_,_,he,_,rfl⟩|⟨_,hs,rfl⟩
  · exact he.1.comparison hw
  · exact Double.comparison h.1 hs.1 hw

theorem drop (hd : Selected d) (h : Model d x) (hr : ¬ ∃ f, Input d x f) :
    normSum x < benchmark := lt_of_not_ge fun hl => hr (inputs hd h hl)

theorem exclusion (hd : Selected d) :
    Nine.Canonical (· < R 7) d.key ↔
      ∀ y, Model d y → benchmark ≤ normSum y → ∀ g, Input d y g → 0 < g (R 7) := by
  rw [exclusion_iff]
  refine ⟨fun h y hy _ g hg => (signs hy hg benchmark_le_R).1.mpr (h y hy),?_⟩
  intro h y hy
  rcases lt_or_ge (normSum y) benchmark with hl|hl
  · exact hl.trans_le benchmark_le_R
  obtain ⟨g,hg⟩ := inputs hd hy hl
  exact (signs hy hg benchmark_le_R).1.mp (h y hy hl g hg)

/-- Exact remaining locus if equality with the global optimum occurs. -/
def AtPrice (d : Site) (l : ℝ) : Prop :=
  l < R 7 ∨ (l = R 7 ∧ ∃ y g, Model d y ∧ normSum y = l ∧
    Input d y g ∧ 0 = g (R 7))

theorem tested (hd : Selected d) : Nine.Canonical (AtPrice d) d.key := by
  intro y hc he
  rcases lt_or_eq_of_le ((isGreatest_R 7).2 ⟨y,hc,rfl⟩ : normSum y ≤ R 7) with h|h
  · exact .inl h
  have ht := transport d hc he h
  have hl := (Transport.switch_related d.place.σ d.place.d y).length
  obtain ⟨g,hg⟩ := inputs hd ht (benchmark_le_R.trans_eq (hl.trans h).symm)
  exact .inr ⟨h,_,g,ht,hl,hg,(signs ht hg benchmark_le_R).2.1.mpr (hl.trans h)⟩

theorem signed (hd : Selected d) (σ : Equiv.Perm (Fin 7)) (e : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1) (he : Exact x (mask σ e (unpack d.key))) :
    AtPrice d (normSum x) := Nine.signed (tested hd) σ e hc he

theorem ratio (hd : Selected d) (σ : Equiv.Perm (Fin 7)) (e : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (mask σ e (unpack d.key))) :
    AtPrice d (normSum x / maxSignedSum x) := Nine.signed_ratio (tested hd) σ e hx he

end QubitSettings.Seven.Census.Deletion.Ten.Prices
