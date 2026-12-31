import QubitMeasurements.Seven.TenDispTest
import QubitMeasurements.SixVectors

/-!
# The equal-price end of the displacement test

The exceptional pair contributes its sum to the ordinary six-column problem.
The cost of splitting that sum is paid with the weighted six-vector inequality.
Everything is in the cap normalization, so no rescaling by a disk radius occurs.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 1200000

noncomputable def merged (x : Fin 7 → V) : Fin 6 → V :=
  ![x 0 + x 1,x 2,x 3,x 4,x 5,x 6]

noncomputable def rest (x : Fin 7 → V) : ℝ := ‖x 2‖ + ‖x 3‖ + ‖x 4‖ + ‖x 5‖ + ‖x 6‖

variable {x : Fin 7 → V}

theorem six_bound (hc : maxSignedSum x ≤ 1) :
    5 * ‖x 0+x 1‖^2 + 4 * ‖x 0+x 1‖ * rest x + 13/5 * (rest x)^2 ≤ 9 := by
  have cap (s : Fin 6 → ℤˣ) : ‖∑ i, s i • merged x i‖ ≤ 1 := by
    have h := maxSignedSum_le_iff.mp hc ![s 0,s 0,s 1,s 2,s 3,s 4,s 5]
    simpa [Fin.sum_univ_succ,merged,smul_add,add_assoc] using h
  have h := SixVec.six_structural cap
  have spread :
      (rest x)^2 / 5 ≤ ‖x 2‖^2 + ‖x 3‖^2 + ‖x 4‖^2 + ‖x 5‖^2 + ‖x 6‖^2 := by
    have p (i : Fin 7) := sq_nonneg (‖x i‖ - rest x / 5)
    unfold rest at p ⊢
    linarith only [p 2,p 3,p 4,p 5,p 6]
  simp [Fin.sum_univ_succ,merged] at h
  unfold rest at spread ⊢
  linarith only [h,spread]

/-- Complete the square for the linear functional on the merged norm and the
sum of the other five lengths. The weight here gives a small extra margin
beyond the 13/25 cutoff in the manuscript. -/
theorem weighted {a t : ℝ} (h : 5*a^2 + 4*a*t + 13/5*t^2 ≤ 9) :
    10389/10000*a + t < 47767/25000 := by
  have p := sq_nonneg ((10*(10389/10000)-25)*a + (13*(10389/10000)-10)*t)
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  linarith only [h,p]

theorem price_gap (hc : maxSignedSum x ≤ 1) (hl : benchmark ≤ normSum x) :
    10389/10000 * ‖x 0+x 1‖ < ‖x 0‖+‖x 1‖ := by
  have h := weighted (six_bound hc)
  have h' := Thirteen.A4.benchmark_lower.trans_le hl
  simp only [normSum, Fin.sum_univ_seven] at h'
  unfold rest at h
  linarith only [h,h']

/-- The auxiliary price s controls the entire split including equality at
the angular cutoff. -/
theorem scalar {a f ρ s : ℝ} (ha : 0 ≤ a) (hf : 0 < f) (hr : 0 ≤ ρ)
    (he : f^2 = 2*s*ρ^2) (hg : a^2 = f^2 - s^2*ρ^2)
    (hs : s ≤ 1) (hp : 10389/10000*a < f) :
    1469/10000 < s ∧ 5217/10000*ρ < a := by
  have h : 1469/10000 < s := by
    by_contra! h
    have ht : (10389/10000*a)^2 < f^2 :=
      pow_lt_pow_left₀ hp (by positivity) (by decide : (2:ℕ) ≠ 0)
    have hk := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg f)
    have hj := congrArg (fun z : ℝ => s*z) he
    change s*f^2 = s*(2*s*ρ^2) at hj
    linarith only [hg,hk,hj,ht,sq_nonneg f]
  have hρ : 0 < ρ := by
    apply lt_of_le_of_ne hr
    intro hn
    rw [← hn] at he
    linarith only [he,sq_pos_of_pos hf]
  refine ⟨h,lt_of_pow_lt_pow_left₀ 2 ha ?_⟩
  have hk := mul_pos (mul_pos (sub_pos.mpr h)
    (show 0 < 2-1469/10000-s by linarith only [hs])) (sq_pos_of_pos hρ)
  linarith only [hk,hg,he,sq_nonneg ρ]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
