import QubitMeasurements.Seven.ChamberMapTriple

/-! An eventually generic perturbation. The argument keeps every possible order of vanishing at zero. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

noncomputable def tilt (x : Cols) (t : ℝ) (i : Fin 7) := x i + t • moment i

theorem insert_constant (a : ℝ) {f : ℝ → ℝ} (hc : Continuous f)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * f t ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [h,self_mem_nhdsWithin] with t ht hp
    change 0 < t at hp
    rw [ha,zero_add]
    exact mul_ne_zero hp.ne' ht
  · have hg : Continuous (fun t => a + t * f t) := by fun_prop
    exact ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_ne (by simpa using ha)

theorem cubic_ne (a b c d : ℝ) (hd : d ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * (b + t * (c + t * d)) ≠ 0 := by
  refine insert_constant a (f := fun t => b + t * (c + t * d)) (by fun_prop) ?_
  refine insert_constant b (f := fun t => c + t * d) (by fun_prop) ?_
  exact insert_constant c continuous_const (Eventually.of_forall fun _ => hd)

theorem tilt_generic (x : Cols) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Generic (tilt x t) := by
  unfold Generic
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · have hm := moment_generic i j k h.1 h.2.1 h.2.2
    simp only [tilt,cubic]
    exact (cubic_ne _ _ _ _ hm).mono fun _ ht _ _ _ => ht
  · exact Eventually.of_forall fun _ a b c => (h ⟨a,b,c⟩).elim

end QubitSettings.Seven.Census.Arrangement
