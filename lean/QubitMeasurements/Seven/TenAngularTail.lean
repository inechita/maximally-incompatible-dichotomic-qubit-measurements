import QubitMeasurements.Seven.TenAngularCut
import QubitMeasurements.Seven.A4Box

/-! Combine the complementary angular gains. A competitive tuple must
pay strictly more than 8/7 times the axis norm in its final three columns.
The bound keeps a square penalty for unequal merged radii. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

open Thirteen.A4 (benchmark_lower)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2400000

theorem complementary {a b ρ f g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < ρ)
    (he : ρ^2 = a^2+b^2) (hf : f^2 = 2*ρ*(ρ-b)) (hg : g^2 < 2*ρ*(ρ-a)) :
    (f+g)^2 + 29/99*(a-b)^2 < 293/125*ρ^2 := by
  have hp : 0 ≤ a+b-ρ := sub_nonneg.mpr (le_of_sq_le_sq
    (by linarith only [he,mul_nonneg ha hb]) (add_nonneg ha hb))
  have hd : 2*(ρ-b)*(ρ-a) = (a+b-ρ)^2 := by linarith only [he]
  have hfg : f*g ≤ 99/70*ρ*(a+b-ρ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow f g]
    have hx := mul_le_mul_of_nonneg_left hg.le (sq_nonneg f)
    rw [hf] at hx ⊢
    linarith only [hx,congrArg (fun t : ℝ => 2*ρ^2*t) hd,sq_nonneg (ρ*(a+b-ρ))]
  linarith only [he,hf,hg,hfg,sq_nonneg (99/70*ρ-a-b),sq_nonneg ρ]

variable {x : Fin 7 → V} {d : Site}

theorem angular_four (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hs : Sector x) :
    (‖x 0‖+‖x 1‖+(‖x 2‖+‖x 3‖))^2 +
      29/99*(‖Y x‖-‖C x‖)^2 < 293/125*‖centre x‖^2 := by
  obtain ⟨_,ha,_,_⟩ := hs.large
  exact complementary (norm_nonneg _) (norm_nonneg _) hs.disk.rn hs.disk.rad
    ha.gain (second_pair_strict hd h hs.disk)

theorem angular_unit (hd : d = site1794 ∨ d = site2170) (h : Model d x) :
    ‖centre x‖^2+‖axis x‖^2 = 1 := by
  have e : (32 : Fin 64) ∈ d.S ∧ 39 ∈ d.S := by
    rcases hd with rfl|rfl <;> decide
  have hh := tight h.2.1 32 e.1
  have hl := tight h.2.1 39 e.2
  rw [row32,norm_add_sq_real] at hh
  rw [row39,norm_sub_sq_real] at hl
  linarith only [hh,hl]

theorem angular_remainder {ρ c F T : ℝ} (_hc : 0 ≤ c) (ht : 0 ≤ T)
    (he : ρ^2+c^2 = 1) (hf : F^2 < 293/125*ρ^2) (hl : benchmark ≤ F+T) :
    8/7*c < T := by
  by_contra! hn
  have hb := pow_lt_pow_left₀ (benchmark_lower.trans_le hl)
    (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  have hu := pow_le_pow_left₀ ht hn 2
  linarith only [he,hf,hb,hu,sq_nonneg (64/49*F-293/125*T)]

theorem angular_tail (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hl : benchmark ≤ normSum x) : 8/7*‖axis x‖ < ‖x 4‖+‖x 5‖+‖x 6‖ := by
  have hh := angular_four hd h (sector hd h hl)
  refine angular_remainder (F := ‖x 0‖+‖x 1‖+(‖x 2‖+‖x 3‖))
    (norm_nonneg _) (by positivity) (angular_unit hd h) ?_ ?_
  · linarith only [hh,sq_nonneg (‖Y x‖-‖C x‖)]
  · rw [normSum,Fin.sum_univ_seven] at hl
    linarith only [hl]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
