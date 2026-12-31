import QubitMeasurements.Seven.TenAdvance
import QubitMeasurements.Seven.TenOuterMass
import QubitMeasurements.Seven.TenJAlgebra
import QubitMeasurements.Seven.TenJSegment
import QubitMeasurements.Seven.TenWRayRoute

/-! Common remaining sign tests for the six A9 masks.
The marked sector accepts either both signed polynomial inequalities
or a tangent valid on any closed axial segment containing the input.
No disjointness of adjacent cells is required. -/

namespace QubitSettings.Seven.Census.Deletion.Ten
open Displacement Displacement.Double Hexagon
open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
local notation "V3" => EuclideanSpace ℝ (Fin 3)
namespace Hexagon.Joint.FlowCube

def Covered (a z k r v w : ℝ) : Prop :=
  Algebra a k r v w ∨
  ∃ l h p d, l ≤ a ∧ a ≤ h ∧ Segment l h z k r v w p d

def Marked : Prop :=
  ∀ a K z k r v w, Cube a K z k r v w →
    ¬ Prism.patch.Inside (r*k) (v*k) (2*v*k^2) → Covered a z k r v w

theorem marked_strict (check : Marked)
    {d : Site} {x : Fin 7 → V3} (hd : d ∈ flowSites) (h : Model d x) :
    normSum x < benchmark := by
  by_contra! hl
  obtain ⟨e,he⟩ := flow_chart hd h hl
  have hb : e.marked.β ≤ e.ξ/2 := by linarith only [e.lower]
  obtain ⟨r,v,w,hr,hv,hs,hc⟩ := regularize (domain e he.1 hl) (flow_moment e he.1 hl)
    hb (by ring)
  by_cases hi : Prism.patch.Inside e.marked.α e.marked.β (e.marked.β*e.ξ)
  · exact hl.not_gt (Prism.patch_strict e he.1 hi)
  rw [hs,hr,hv] at hi
  have hm := Outer.square_bound e he.1 hl
  rcases check _ _ _ _ _ _ _ hc hi with ha|⟨l,u,p,c,h₁,h₂,h₃⟩
  · exact hl.not_gt (affine_strict e he.1 hr hv hs hc hm ((algebra_iff hc).mp ha))
  · exact hl.not_gt (Segment.strict e he.1 hr hv hs hc hm h₃ h₁ h₂)

end Hexagon.Joint.FlowCube

namespace Coupled
open Hexagon.Joint.FlowCube
open Tail.Polar

theorem canonical (hf : Marked) (hp : WideRoutes) (k : ℕ) (hk : k ∈ Prices.keys) :
    Nine.Canonical (· < R 7) k := by
  obtain ⟨d,hd,rfl⟩ := (Prices.mem_keys _).mp hk
  apply (exclusion_iff d).mpr
  intro y hy
  rcases hd with hd|hd
  · exact (marked_strict hf hd hy).trans_le benchmark_le_R
  · exact (routes_strict hp hd hy).trans_le benchmark_le_R

variable {x : Fin 7 → V3}
theorem signed (hf : Marked) (hp : WideRoutes) (k : ℕ) (hk : k ∈ Prices.keys)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1) (he : Exact x (mask σ d (unpack k))) :
    normSum x < R 7 :=
  Nine.signed (canonical hf hp k hk) σ d hc he

theorem signed_ratio (hf : Marked) (hp : WideRoutes) (k : ℕ) (hk : k ∈ Prices.keys)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (mask σ d (unpack k))) :
    normSum x / maxSignedSum x < R 7 :=
  Nine.signed_ratio (canonical hf hp k hk) σ d hx he

theorem outside (hf : Marked) (hp : WideRoutes)
    (k : ℕ) (hk : k ∈ keyList) (ho : k ∉ Advance.other) :
    Nine.Canonical (· < R 7) k := by
  by_cases hs : k ∈ Prices.keys
  · exact canonical hf hp k hs
  exact Advance.cut k hk (fun h => ho (List.mem_filter.mpr ⟨h,decide_eq_true hs⟩))

theorem value (hf : Marked) (hp : WideRoutes) :
    R 7 = 4 / 3 + 1 / √3 ↔ ∀ k ∈ Advance.other, Nine.Canonical (· ≤ benchmark) k :=
  (partial_value_iff (keep := (· ∈ Advance.other)) (outside hf hp)).trans Advance.other_remaining

theorem reduction (hf : Marked) (hp : WideRoutes) :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      ∀ k ∈ Advance.other, Nine.Canonical (· < benchmark) k :=
  (partial_gamma_and_unique_iff (keep := (· ∈ Advance.other)) (outside hf hp)).trans
    Advance.other_remaining

end Coupled
end QubitSettings.Seven.Census.Deletion.Ten
