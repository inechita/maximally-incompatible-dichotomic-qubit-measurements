import QubitMeasurements.Seven.TenCapSealed
import QubitMeasurements.Seven.TenCapFrame

/-! Use the original chart for two active projections and the auxiliary subdivision for either capped endpoint. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Capped

open Thirteen
open Thirteen.A4
open Thirteen.Twin (image long short compare_image)

local notation "V3" => EuclideanSpace ℝ (Fin 3)

noncomputable section

def price6 (s : Parameters) := s.projection6 ^ 2 / (1 - 8 * s.k)
def price7 (s : Parameters) := s.projection7 ^ 2 / (1 - 8 * s.k)

theorem reject_paid {s : Parameters} (hd : s.Domain)
    (h : Pass (s.six - 2 * s.k * min (price6 s) 1)
      (s.seven - 2 * s.k * min (price7 s) (1 / 3)) s.T) : False := by
  have h6 : s.six ≤ bare6 s := by
    rw [Parameters.six,Parameters.variance,bare6]
    linarith only [sq_nonneg (s.mean - s.e)]
  have h7 : s.seven ≤ bare7 s := by
    rw [Parameters.seven,Parameters.variance,bare7]
    linarith only [sq_nonneg (s.mean - s.e)]
  have ha : ¬ Auxiliary s := clear_root s (Boxes.root_fits hd) hd
  have hx : 0 < 1 - 8 * s.k := by linarith [hd.missing]
  rcases le_total 1 (price6 s) with h6'|h6'
  · rw [min_eq_right h6',mul_one] at h
    have hpos : 0 ≤ 2 * s.k * min (price7 s) (1 / 3) :=
      mul_nonneg (mul_nonneg (by norm_num) hd.positive.le)
        (le_min (div_nonneg (sq_nonneg _) hx.le) (by norm_num))
    exact ha (.inl (pass_mono h (sub_le_sub_right h6 _) (le_trans (sub_le_self _ hpos) h7)))
  rw [min_eq_left h6'] at h
  rcases le_total (1 / 3) (price7 s) with h7'|h7'
  · rw [min_eq_right h7'] at h
    apply ha
    apply Or.inr
    apply pass_mono h
    · have he := (hd.lengths s.e (by simp)).1
      have hm := (Parameters.mean_box s hd).1
      have ho := eliminate_length s.k s.mean s.e
        ((s.g + s.d) * (1 - 2 * s.k / (s.g * s.d))) hd.positive (by linarith) he hx
      rw [Parameters.six,Parameters.variance,price6,Parameters.projection6,Parameters.bound6]
      linarith only [ho]
    · linarith only [h7]
  rw [min_eq_left h7'] at h
  have hp : s.Passes := by
    simpa only [Parameters.Passes,Parameters.margin,zero_mul,sub_zero,add_zero,
      one_mul,sub_self,mul_zero,zero_add,price6,price7] using h
  exact Boxes.no_chart _ _ _ (Parameters.chart_ok hd hp)

variable {x u : Fin 7 → V3} {S : Finset (Fin 64)} {k p : ℝ}

theorem reject_equality (hc : maxSignedSum x ≤ 1) (he : Paired.Rows x S)
    (hg : Geometry x k)
    (full : ∀ {u}, Directions x u →
      2 * errorSq x u + 2 * k * min (‖image (long 5) u‖ ^ 2) (1 / 3) ≤ originalBudget x)
    (reduced : ∀ {v}, Directions (merged x) v →
      2 * errorSq (merged x) v + 2 * k * min (‖image (short 5) v‖ ^ 2) 1 ≤ budget (merged x))
    (ho : normSum x = R 7) : False := by
  obtain ⟨u,hu⟩ := directions_exist x
  obtain ⟨v,hv⟩ := directions_exist (merged x)
  obtain ⟨p,hp⟩ := Paired.balanced hg hu hc he ho
  have hs : benchmark ≤ normSum x := ho.symm ▸ benchmark_le_R
  have hk : 0 ≤ 2 * k := mul_nonneg (by norm_num) hg.positive.le
  have hb : 0 ≤ originalBudget x :=
    le_trans (add_nonneg (mul_nonneg (by norm_num) (error_nonneg _ _))
      (mul_nonneg hk (le_min (sq_nonneg _) (by norm_num)))) (full hu)
  have hd := Paired.domain he hp hs hb
  obtain ⟨h6,h7⟩ := scalar_budgets hs hd
  let s := params x k p
  have h6' : 2 * errorSq (merged x) v ≤ s.six - 2 * k * min (price6 s) 1 := by
    apply le_sub_iff_add_le.mpr
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (min_le_min ?_ le_rfl) hk)) ((reduced hv).trans h6)
    exact compare_image hg (Paired.project_short he hg hv)
  have h7' : 2 * errorSq x u ≤ s.seven - 2 * k * min (price7 s) (1 / 3) := by
    apply le_sub_iff_add_le.mpr
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (min_le_min ?_ le_rfl) hk)) ((full hu).trans h7)
    exact compare_image hg (Paired.project_full hu he hg)
  apply reject_paid hd
  apply eliminate_blend
  intro t ht
  have hh := blend x u v t
  rw [discrepancy_eq hp hv] at hh
  apply sub_nonneg.mpr
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left h6' (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h7' ht.1))

end

end QubitSettings.Seven.Census.Deletion.Ten.Capped
