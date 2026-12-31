import QubitMeasurements.Seven.TenSparsePair
import QubitMeasurements.Seven.SplitPairFlex

/-!
# Displacing a two-contact pair

In cap units, write L for the vertex with both single flips active.
Vary the two columns in opposite directions. If the gradient F of this
variation equals ξ L + μ (R-L), the active vertex R receives at least
half of the total coefficient ξ. Eliminate μ before extracting any
coordinate of the chord. No positive price at L is assumed.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement

open Thirteen.A4
local notation "V" => EuclideanSpace ℝ (Fin 3)

structure Price (F L R : V) (f ξ μ : ℝ) : Prop where
  low : ξ ≤ 2*μ
  high : μ ≤ ξ
  strict : f < ξ
  move : F = ξ • L + μ • (R-L)
  elimination : 2*μ*(ξ-f) = ξ^2 - 2*ξ*f + ‖F‖^2
  norm : ‖F‖^2 ≤ ξ^2
  chord : μ * ‖R-L‖^2 = 2*(ξ-f)

set_option maxHeartbeats 1800000

theorem prices {F L R : V} {f : ℝ}
    (hl : ‖L‖^2 = 1) (hr : ‖R‖^2 = 1) (hd : R ≠ L)
    (hf : 0 < f) (ha : inner ℝ L F = f) (hb : f ≤ inner ℝ R F)
    (ht : ∀ v, inner ℝ R v < 0 → inner ℝ L v < 0 → inner ℝ F v ≤ 0) :
    ∃ ξ μ : ℝ, Price F L R f ξ μ := by
  let n := (1/2 : ℝ) • (R+L)
  let d := (1/2 : ℝ) • (R-L)
  have hn : n+d = R := by unfold n d; module
  have hm : n-d = L := by unfold n d; module
  have ho : inner ℝ n d = 0 := by
    rw [← hn,norm_add_sq_real] at hr
    rw [← hm,norm_sub_sq_real] at hl
    linarith only [hr,hl]
  have hd' : 0 < ‖d‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply hd
    rw [← hn,← hm,h,add_zero,sub_zero]
  have he : 0 < inner ℝ F n := by
    rw [real_inner_comm]
    unfold n
    rw [real_inner_smul_left,inner_add_left,ha]
    linarith only [hf,hb]
  have hp : 0 ≤ inner ℝ F d := by
    rw [real_inner_comm]
    unfold d
    rw [real_inner_smul_left,inner_sub_left,ha]
    linarith only [hb]
  have hr' : 0 < ‖n‖^2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro h
    rw [h,inner_zero_right] at he
    exact he.false
  have hs : InwardTest F n d := by
    intro v
    rw [hn,hm]
    exact ht v
  let p := inner ℝ F d / ‖d‖
  have hdF : inner ℝ F d = ‖d‖ * p := by
    unfold p
    exact (mul_div_cancel₀ _ hd'.ne').symm
  obtain ⟨hg,hk⟩ := two_normals hs ho rfl hr' hd' rfl hdF
  let ξ := inner ℝ F n / ‖n‖^2
  let β := p / ‖d‖
  let μ := (ξ+β)/2
  have hξ : 0 < ξ := div_pos he hr'
  have hβ : 0 ≤ β := div_nonneg (div_nonneg hp hd'.le) hd'.le
  have hβ' : β ≤ ξ := (div_le_div_iff₀ hd' hr').mpr (by
    rw [mul_comm (inner ℝ F n)]
    exact hk)
  have hμ : 0 < μ := by unfold μ; linarith only [hξ,hβ]
  have hlower : ξ ≤ 2*μ := by unfold μ; linarith only [hβ]
  have hupper : μ ≤ ξ := by unfold μ; linarith only [hβ']
  have hz : F = ξ • L + μ • (R-L) := by
    change F = ξ • n + β • d at hg
    exact hg.trans (by unfold n d μ; module)
  have hd2 : 0 < ‖R-L‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hd))
  rw [norm_sub_sq_real,hr,hl,real_inner_comm L R] at hd2
  have hdiff : ξ-f = μ*(1-inner ℝ L R) := by
    have h := congrArg (fun v : V => inner ℝ L v) hz
    simp only [inner_add_right,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,
      hl,ha] at h
    linarith only [h]
  have hstrict : f < ξ := by
    apply sub_pos.mp
    rw [hdiff]
    exact mul_pos hμ (by linarith only [hd2])
  have helim : 2*μ*(ξ-f) = ξ^2 - 2*ξ*f + ‖F‖^2 := by
    have heq : F - ξ • L = μ • (R-L) := by rw [hz]; abel
    have h := congrArg (fun v : V => ‖v‖^2) heq
    change ‖F - ξ • L‖^2 = ‖μ • (R-L)‖^2 at h
    rw [norm_sub_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
      real_inner_smul_right,real_inner_comm L F,ha,
      norm_sub_sq_real,hr,hl,real_inner_comm L R] at h
    have hh := congrArg (fun v : ℝ => μ*v) hdiff
    change μ*(ξ-f) = μ*(μ*(1-inner ℝ L R)) at hh
    linarith only [h,hh]
  refine ⟨ξ,μ,hlower,hupper,hstrict,hz,helim,?_,?_⟩
  · linarith only [helim,mul_le_mul_of_nonneg_right hupper (sub_nonneg.mpr hstrict.le)]
  · rw [norm_sub_sq_real,hr,hl,real_inner_comm L R,hdiff]
    ring

theorem Price.height {F L R : V} {f ξ μ : ℝ} (h : Price F L R f ξ μ) (v : V) :
    2*(ξ-f)*(inner ℝ F v - ξ*inner ℝ L v) =
      (ξ^2 - 2*ξ*f + ‖F‖^2) * inner ℝ (R-L) v := by
  rw [← h.elimination,h.move,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  ring

end QubitSettings.Seven.Census.Deletion.Ten.Displacement
