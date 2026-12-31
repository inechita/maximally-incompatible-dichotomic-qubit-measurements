import QubitMeasurements.Seven.TenJTable
import QubitMeasurements.Seven.TenWideNegative
import QubitMeasurements.Seven.TenJoint3011Residual
import QubitMeasurements.Seven.TenJoint837Rest
import QubitMeasurements.Seven.TenJControls

/-!
# Remaining twelve-contact bounds
The polynomial hypotheses below have separate data and mathematical content.
A traversal proves the shape of the partition. Each retained box still needs
its three price inequalities. Neither search output nor a count proves them.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Milestone82

open Displacement Displacement.Double Hexagon Joint.FlowCube Tail.Polar
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
variable {x : Fin 7 → V3}

theorem flow (hf : Plan.Residual) {d : Site} (hd : d ∈ flowSites) (h : Model d x) :
    normSum x < benchmark := by
  by_contra! hl
  obtain ⟨e,he⟩ := flow_chart hd h hl
  have hb : e.marked.β ≤ e.ξ/2 := by linarith only [e.lower]
  obtain ⟨r,v,w,hr,hv,hs,hc⟩ := regularize (Joint.domain e he.1 hl)
    (Joint.flow_moment e he.1 hl) hb (by ring)
  exact hl.not_gt (Triple.strict e he.1 hr hv hs hc (Plan.uniform hf hc))

theorem six (hf : Plan.Residual) (hp : WideNegative) (k : ℕ) (hk : k ∈ Prices.keys) :
    Nine.Canonical (· < R 7) k := by
  obtain ⟨d,hd,rfl⟩ := (Prices.mem_keys _).mp hk
  apply (exclusion_iff d).mpr
  intro y hy
  rcases hd with hd|hd
  · exact (flow hf hd hy).trans_le benchmark_le_R
  · exact (wide_strict hp hd hy).trans_le benchmark_le_R

theorem signed (hf : Plan.Residual) (hp : WideNegative) (k : ℕ) (hk : k ∈ Prices.keys)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1) (he : Exact x (mask σ d (unpack k))) :
    normSum x < R 7 :=
  Nine.signed (six hf hp k hk) σ d hc he

theorem signed_ratio (hf : Plan.Residual) (hp : WideNegative) (k : ℕ) (hk : k ∈ Prices.keys)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (mask σ d (unpack k))) :
    normSum x / maxSignedSum x < R 7 :=
  Nine.signed_ratio (six hf hp k hk) σ d hx he

theorem outside (hf : Plan.Residual) (hp : WideNegative)
    (k : ℕ) (hk : k ∈ keyList) (ho : k ∉ Advance.other) :
    Nine.Canonical (· < R 7) k := by
  by_cases hs : k ∈ Prices.keys
  · exact six hf hp k hs
  exact Advance.cut k hk (fun h => ho (List.mem_filter.mpr ⟨h,decide_eq_true hs⟩))

theorem value (hf : Plan.Residual) (hp : WideNegative) :
    R 7 = 4 / 3 + 1 / √3 ↔ ∀ k ∈ Advance.other, Nine.Canonical (· ≤ benchmark) k :=
  (partial_value_iff (keep := (· ∈ Advance.other)) (outside hf hp)).trans Advance.other_remaining

theorem operational (hf : Plan.Residual) (hp : WideNegative) :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      ∀ k ∈ Advance.other, Nine.Canonical (· < benchmark) k :=
  (partial_gamma_and_unique_iff (keep := (· ∈ Advance.other)) (outside hf hp)).trans
    Advance.other_remaining

end QubitSettings.Seven.Census.Deletion.Ten.Milestone82
