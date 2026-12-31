import QubitMeasurements.Seven.TenFourMove
import QubitMeasurements.Seven.TenFourOpt
import QubitMeasurements.Seven.TenFourTrace
import QubitMeasurements.Seven.TenFourData

/-! The four exceptional columns. All other contact words see zero
velocity. The comparisons apply to global optimizers, including ties. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Four

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Thirteen.A4 (row Directions directions_exist frame errorSq)
open Thirteen.SixContacts (change_sum flip)
open Tangent (cost rate)
noncomputable section

theorem transverse {x u : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (hn : ∀ i, x i ≠ 0) (hu : Directions x u) (h : Slack.deficit x 0 = 0)
    {v : V} (hv : ‖v‖ = 1) (ho : ⟪row x 0,v⟫ = 0) (i : Fin 7) :
    ‖x i‖^2 ≤ 1-heights u v i := by
  let n := row x 0
  have he : ‖n‖ ^ 2 = 1 := (sub_eq_zero.mp h).symm
  have ha := Parallel.orient hc h i
  rw [show Slack.word 0 i = 1 by fin_cases i <;> rfl] at ha
  change ‖x i‖^2 ≤ ((1 : ℤ) : ℝ)*⟪x i,n⟫ at ha
  rw [Int.cast_one,one_mul] at ha
  have hb : ‖x i‖ ≤ ⟪u i,n⟫ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (hn i))
    rw [← real_inner_smul_left,← hu.along,← sq]
    exact ha
  have hy := sq_nonneg ‖u i - ⟪u i,n⟫ • n - ⟪u i,v⟫ • v‖
  rw [← real_inner_self_eq_norm_sq] at hy
  change ⟪n,v⟫ = 0 at ho
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right] at hy
  simp only [real_inner_self_eq_norm_sq,real_inner_comm (u i) n,real_inner_comm (u i) v,
    real_inner_comm n v,hu.unit,hv,he,ho] at hy
  unfold heights
  linarith only [hy,pow_le_pow_left₀ (norm_nonneg _) hb 2]

theorem core : Core := by
  intro x S d hc he hb hm
  apply lt_of_le_of_ne (show normSum x ≤ R 7 from (isGreatest_R 7).2 ⟨x,hc,rfl⟩)
  intro hl
  obtain ⟨v,hv,h₀,hd,_⟩ := Motion.normal (row x 0) (row x d) 0
  obtain ⟨u,hu⟩ := directions_exist x
  have hn := nonzero_of_optimal hc hl
  have hz := transverse hc hn hu ((he _).mpr hm.1) hv h₀
  have ht : (∑ i : Fin 4, ‖x (idx i)‖ * heights u v (idx i)) ≤ total x u v := by
    have h (i) : 0 ≤ ‖x i‖ * heights u v i := mul_nonneg (norm_nonneg _) (sq_nonneg _)
    have split : total x u v = (∑ i : Fin 4, ‖x (idx i)‖ * heights u v (idx i)) +
        ∑ j : Fin 3, ‖x (Fin.natAdd 4 j)‖ * heights u v (Fin.natAdd 4 j) :=
      Fin.sum_univ_add (a := 4) (b := 3) (fun i => ‖x i‖ * heights u v i)
    rw [split]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => h _)
  have low : (9553:ℝ)/5000 ≤ normSum x := by
    rw [hl]
    exact le_trans (by norm_num : (9553:ℝ)/5000 ≤ 47767/25000)
      (Thirteen.A4.benchmark_lower.le.trans benchmark_le_R)
  obtain ⟨hT,j,hj⟩ := four_gain (fun i => ‖x (idx i)‖) (fun i => heights u v (idx i))
    (fun i => norm_pos_iff.mpr (hn _)) (fun i => hz _) (fun _ => sq_nonneg _) ht low
    (trace hu hv (hb _ hu))
  exact hj.not_ge (bend_le hc hl he hm hu hv h₀ hd hT (idx j))

theorem strict {k : ℕ} (hk : k ∈ keysFour) : Nine.Canonical (· < R 7) k :=
  excluded core hk

end

end QubitSettings.Seven.Census.Deletion.Ten.Four
