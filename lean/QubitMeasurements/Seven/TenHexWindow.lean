import QubitMeasurements.Seven.TenHexDeletion
import QubitMeasurements.Seven.TenHexBoundEdge
import QubitMeasurements.Seven.TenHexBoundOuter
import QubitMeasurements.Seven.TenHexBoundSide
import QubitMeasurements.Seven.TenHexSeam
import QubitMeasurements.Seven.TenHexSegment

/-! The cap-normalized domain on all seven A9 masks.
The strict length windows and total second moment accompany the same
projected heights as the stationarity equations. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement Thirteen.A4 Allocation
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2400000
variable {x : Fin 7 → V} {d : Site}

theorem all_budget (hd : d ∈ sites) : BudgetAt d := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cap515
  · exact cap748
  · exact cap1324
  · exact cap1794
  · exact cap2170
  · exact cap2403
  · exact cap2473

def Band (r : ℝ) : Prop := 77/1000 < r ∧ r < 47/100
def Boxed {a K g : ℝ} (p : Pair a K g) : Prop :=
  Band p.α ∧ Band p.β ∧ 293/1000 < p.cost ∧ p.cost < 4/5

structure Window {z : ℝ} (s : Frame z) : Prop where
  axis : Band s.a
  left : Boxed s.left
  marked : Boxed s.marked
  right : Boxed s.right
  merged : Merged s
  total : s.a^2 + s.left.α^2 + s.left.β^2 + s.marked.α^2 + s.marked.β^2 +
    s.right.α^2 + s.right.β^2 + 2/3*z^2 ≤ 3

theorem windows (hd : d ∈ sites) (h : Model d x) (hb : benchmark ≤ normSum x) :
    (∀ i, Band ‖x i‖) ∧
    (∀ i j, i ≠ j → 293/1000 < ‖x i‖ + ‖x j‖ ∧ ‖x i‖ + ‖x j‖ < 4/5) := by
  have hv := all_budget hd h.1 h.2.1
  refine ⟨(length_box hb hv).1,?_⟩
  intro i j hij
  refine pair_box _ _ _ (benchmark_lower.trans_le hb) fun z => ?_
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j} : Finset (Fin 7)))
    (f := fun t => (‖x t‖-z)^2) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair hij] at hs
  exact hs.trans (scatter x z hv)

theorem same_frame {p : Fin 64} {t : Bool} {u v : V}
    (hd : d ∈ sites) (h : Model d x) (hb : benchmark ≤ normSum x)
    (s : Ready x p t u v) : Window s.frame := by
  obtain ⟨hi,hp⟩ := windows hd h hb
  have hv := all_budget hd h.1 h.2.1
  refine ⟨hi 0,⟨hi 1,hi 2,hp 1 2 (by decide)⟩,
    ⟨hi 3,hi 4,hp 3 4 (by decide)⟩,⟨hi 5,hi 6,hp 5 6 (by decide)⟩,merged_cost s h.1 hb,?_⟩
  change ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2 + ‖x 3‖^2 + ‖x 4‖^2 +
    ‖x 5‖^2 + ‖x 6‖^2 + 2/3*(normSum x)^2 ≤ 3
  rw [originalBudget,Fin.sum_univ_seven] at hv
  linarith only [hv]

theorem flow_window (hd : d ∈ flowSites) (h : Model d x) (hb : benchmark ≤ normSum x) :
    ∃ s : Flow (normSum x), Window s.toFrame := by
  obtain ⟨hi,hj,hq,ht,ha,hb'⟩ := flow_inputs hd
  have hs : d ∈ sites := by
    simp only [flowSites,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> simp [sites]
  obtain ⟨u,s,ξ,μ,hr⟩ := h.2.2.2
  rw [hi,hj,hq] at hr
  obtain ⟨L,M,w⟩ := Live.extract ⟨h.1,h.2.1,h.2.2.1⟩ ht
  obtain ⟨e,he⟩ := w.fixedFlow h.1 hr ha hb'
  exact ⟨e,he.symm ▸ same_frame hs h hb w⟩

theorem seam_window (h : Model site748 x) (hb : benchmark ≤ normSum x) :
    ∃ s : Seam (normSum x), Window s.toFrame := by
  have w : Live x S748 := ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨u,s,ξ,μ,hr⟩ := h.2.2.2
  obtain ⟨L,M,hm⟩ := w.extract loose_inputs
  obtain ⟨e,he⟩ := hm.fixedSeam h.1 (w.spare (by decide : (21 : Fin 64) ∉ S748)) hr
  exact ⟨e,he.symm ▸ same_frame (by simp [sites]) h hb hm⟩

theorem window_compare (h : ∀ {z : ℝ} (s : Flow z), Window s.toFrame → z < R 7)
    {k : ℕ} (hk : k ∈ flowKeys) : Nine.Canonical (· < R 7) k := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hk
  apply (exclusion_iff d).mpr
  intro y hy
  rcases lt_or_ge (normSum y) benchmark with h'|h'
  · exact h'.trans_le benchmark_le_R
  obtain ⟨e,he⟩ := flow_window hd hy h'
  exact h e he

theorem seam_window_compare (h : ∀ {z : ℝ} (s : Seam z), Window s.toFrame → z < R 7) :
    Nine.Canonical (· < R 7) 3298542355795 := by
  apply (exclusion_iff site748).mpr
  intro y hy
  rcases lt_or_ge (normSum y) benchmark with h'|h'
  · exact h'.trans_le benchmark_le_R
  obtain ⟨e,he⟩ := seam_window hy h'
  exact h e he

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
