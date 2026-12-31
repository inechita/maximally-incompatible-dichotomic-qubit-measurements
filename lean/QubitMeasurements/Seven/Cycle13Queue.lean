import QubitMeasurements.Seven.Cycle13Results

/-!
# Exhaustion of the supplied thirteen-contact cycle list

Only the proved exclusions justify the filter. The method tags allow
a comparison with the earlier work list and keep zero tests distinct
from later arguments with additional geometric hypotheses.
-/

namespace QubitSettings.Seven.Census.Thirteen.Cycles

local notation "V3" => EuclideanSpace ℝ (Fin 3)

def tasks := Perpendicular.tasks.filter fun q => decide (q.2.2 ≠ .cycle)

def zeros := tasks.filter fun q => decide (q.2.2 = .zero)

def retained := tasks.filter fun q => decide (q.2.2 ≠ .zero)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem all_cycles :
    indexed = (Perpendicular.tasks.filter (fun q => decide (q.2.2 = .cycle))).map
      (fun q => (q.1, q.2.1)) := by
  rw [addresses]
  decide +kernel

theorem task_addresses :
    tasks.map (fun q => (q.1, q.2.1)) =
      pending.map (fun u => (((13 : ℕ), u.2), u.1.1)) := by decide +kernel

theorem unique_ids : (tasks.map Prod.fst).Nodup :=
  Perpendicular.unique_ids.sublist
    ((show tasks.Sublist Perpendicular.tasks from List.filter_sublist).map Prod.fst)

theorem group_sizes :
    zeros.length = 5 ∧ retained.length = 48 ∧
    (retained.filter fun q => q.2.2.group == 2).length = 20 ∧
    (retained.filter fun q => q.2.2.group == 3).length = 25 ∧
    (retained.filter fun q => q.2.2.group == 4).length = 3 := by decide +kernel

theorem zero_addresses :
    zeros.map (fun q => (q.1, q.2.1)) =
      [((13,17),16115060829), ((13,412),175990714468541), ((13,523),668580379509783),
       ((13,710),36028806712263079), ((13,883),576460762186842139)] := by decide +kernel

theorem a4_open : ((13,6),15036883175,.block1 4) ∈ retained := by decide +kernel

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem task_keys : remaining = (tasks.map (fun q => q.2.1)).toFinset := by
  have he := congrArg (List.map Prod.snd) task_addresses
  simp only [List.map_map, Function.comp_def] at he
  rw [pending_keys, he]

theorem task_partition (q : (ℕ × ℕ) × ℕ × Perpendicular.Method) :
    (q ∈ tasks ↔ q ∈ zeros ∨ q ∈ retained) ∧ ¬ (q ∈ zeros ∧ q ∈ retained) := by
  simp only [zeros, retained, List.mem_filter, decide_eq_true_eq]
  by_cases h : q.2.2 = .zero <;> simp [h]

/-- A row bearing a cycle tag is excluded because it has a checked proof
at the same count, local index and exact key. -/
theorem exclude_cycle {i k : ℕ} (h : ((13,i),k,.cycle) ∈ Perpendicular.tasks)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack k)) := by
  have hm : ((13,i),k) ∈ indexed := by
    rw [all_cycles]
    exact List.mem_map.mpr ⟨((13,i),k,.cycle), List.mem_filter.mpr ⟨h, decide_eq_true rfl⟩, rfl⟩
  exact (no_indexed hm σ d hc).2

end QubitSettings.Seven.Census.Thirteen.Cycles
