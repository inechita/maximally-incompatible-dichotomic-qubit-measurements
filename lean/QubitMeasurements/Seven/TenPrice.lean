import QubitMeasurements.Seven.TenMotion

/-! Exact first variation on the full active set. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Thirteen.A4 (row)
open ContactRank (contacts)

noncomputable def price (x y : Fin 7 → V) : ℝ := ∑ i, ⟪x i, y i⟫ / ‖x i‖

variable {x : Fin 7 → V}

theorem rate_zero (hc : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (y : Fin 7 → V) (h : ∀ t ∈ contacts x, ⟪row x t, row y t⟫ = 0) :
    price x y = 0 := by
  have hv (p : Fin 7 → V) (hp : ∀ t ∈ contacts x, ⟪row x t, row p t⟫ = 0) :
      price x p ≤ 0 := by
    have hw := Motion.weak hc hl (fun _ => 0) p (by simp) (by
      intro t ht
      have hz : row (fun _ : Fin 7 => (0 : V)) t = 0 := by simp [row]
      rw [hz, hp t ht]
      simp)
    simpa [price] using hw
  have hn := hv (fun i => -y i) (by
    intro t ht
    have hh : row (fun i => -y i) t = -row y t := by simp [row, Finset.sum_neg_distrib]
    rw [hh, inner_neg_right, h t ht, neg_zero])
  have hk : -price x y ≤ 0 := by
    simpa only [price, inner_neg_right, neg_div, Finset.sum_neg_distrib] using hn
  exact le_antisymm (hv _ h) (by linarith only [hk])

theorem rate_constant (hc : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (y : Fin 7 → V) (r : ℝ)
    (h : ∀ t ∈ contacts x, ⟪row x t, row y t⟫ = r) :
    price x y = r * normSum x := by
  have H := rate_zero hc hl (fun i => y i - r • x i) (by
    intro t ht
    have hn : ‖row x t‖ = 1 := (Finset.mem_filter.mp ht).2
    have e : row (fun i => y i - r • x i) t = row y t - r • row x t := by
      simp only [row, smul_sub, smul_comm (_ : ℤˣ) r, Finset.sum_sub_distrib, Finset.smul_sum]
    rw [e, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, h t ht]
    ring)
  have e (i : Fin 7) :
      ⟪x i, y i - r • x i⟫ / ‖x i‖ = ⟪x i, y i⟫ / ‖x i‖ - r * ‖x i‖ := by
    have hp := norm_ne_zero_iff.mpr (nonzero_of_optimal hc hl i)
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  unfold price at H
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum] at H
  exact sub_eq_zero.mp H

end QubitSettings.Seven.Census.Deletion.Ten
