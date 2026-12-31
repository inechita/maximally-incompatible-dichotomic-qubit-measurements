import QubitMeasurements.Seven.TenTangent
import QubitMeasurements.Seven.TenFourBridge

/-! A direct variation in place of the contact multipliers.
The scalar g is free. At ordinary rows the cost of the acceleration
is a negative square. At either exceptional row the normal is perpendicular
to the velocity, so the same acceleration pays its exact squared speed. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Four

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Thirteen.A4 (row Directions directions_exist frame errorSq)
open Thirteen.SixContacts (change_sum flip)
open Tangent (cost rate)
noncomputable section

def drift (v : V) : Fin 7 → V := ![v,v,v,-v,0,0,0]

def push (x : Fin 7 → V) (v : V) (g a : ℝ) (j : Fin 7) (i : Fin 7) : V :=
  -(a • x i) - (4*g^2*⟪x i,v⟫) • v + if i = j then (8*g) • v else 0

variable {x u : Fin 7 → V} {S : Finset (Fin 64)} {d : Fin 64} {v : V}

theorem drift_row (hm : FourMarks S d) (v : V) {t : Fin 64} (ht : t ∈ S) :
    row (drift v) t = if t = 0 ∨ t = d then v+v else 0 := by
  have h := hm.2.2.2 t ht
  rw [show row (drift v) t =
      ((Slack.word t 0 : ℤ) + (Slack.word t 1 : ℤ) + (Slack.word t 2 : ℤ) -
        (Slack.word t 3 : ℤ)) • v from by
      simp [row,drift,Fin.sum_univ_succ,Units.smul_def,add_smul,sub_smul]
      abel,h]
  split <;> simp [two_smul]

theorem push_row (x : Fin 7 → V) (v : V) (g a : ℝ) (j : Fin 7) (t : Fin 64) :
    row (push x v g a j) t =
      -(a • row x t) - (4*g^2*⟪row x t,v⟫) • v + Slack.word t j • ((8*g) • v) := by
  have aux (i) : Slack.word t i • ((4*g^2*⟪x i,v⟫) • v) =
      (4*g^2*⟪Slack.word t i • x i,v⟫) • v := by
    rcases Int.units_eq_one_or (Slack.word t i) with h|h <;>
      simp [h,Units.smul_def,mul_neg]
  simp only [push,row,smul_add,smul_sub,smul_neg,aux,smul_ite,smul_zero,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    if_true, smul_comm (_ : ℤˣ) a, ← Finset.smul_sum, ← Finset.sum_smul,
    ← Finset.mul_sum, ← sum_inner]

theorem acceleration (hc : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (he : Transport.Exact x S) (hm : FourMarks S d)
    (hv : ‖v‖ = 1) (h₀ : ⟪row x 0,v⟫ = 0) (hd : ⟪row x d,v⟫ = 0)
    (g a : ℝ) (j : Fin 7) (ha : 4 < a) :
    (∑ i, cost (x i) (drift v i) (push x v g a j i)) ≤ 0 := by
  apply Tangent.average hc hl
  intro t ht
  have hn : ‖row x t‖ = 1 := (Finset.mem_filter.mp ht).2
  have hh := (he t).mp ((ContactRank.exact_contacts x t).mpr ht)
  rw [drift_row hm _ hh,push_row,inner_add_right,inner_sub_right,
      inner_neg_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  split
  · next e =>
    have ho : ⟪row x t,v⟫ = 0 := by rcases e with rfl|rfl <;> assumption
    rw [inner_add_right,← two_smul ℝ v,norm_smul,hv]
    rcases Int.units_eq_one_or (Slack.word t j) with h | h <;>
      norm_num [h, Units.smul_def, real_inner_smul_right,ho] <;> linarith only [ha]
  · rcases Int.units_eq_one_or (Slack.word t j) with h | h
    · simp [h,real_inner_smul_right]
      linarith only [ha,sq_nonneg (g*⟪row x t,v⟫-1)]
    · simp [h,Units.smul_def,real_inner_smul_right]
      linarith only [ha,sq_nonneg (g*⟪row x t,v⟫+1)]

def idx (i : Fin 4) : Fin 7 := i.castLE (by decide)
def heights (u : Fin 7 → V) (v : V) (i : Fin 7) := ⟪u i,v⟫^2
def total (x u : Fin 7 → V) (v : V) := ∑ i, ‖x i‖ * heights u v i
def bend (x u : Fin 7 → V) (v : V) := ∑ i : Fin 4, (1-heights u v (idx i))/‖x (idx i)‖

theorem payment (hn : ∀ i, x i ≠ 0) (hu : Directions x u) (hv : ‖v‖ = 1)
    (g a : ℝ) (j : Fin 7) :
    (∑ i, cost (x i) (drift v i) (push x v g a j i)) =
      bend x u v - a * normSum x - 4*g^2*total x u v + 8*g*⟪u j,v⟫ := by
  have eq (i) : cost (x i) (drift v i) (push x v g a j i) =
      (‖drift v i‖^2 - ⟪u i,drift v i⟫^2)/‖x i‖ - a * ‖x i‖ -
        4*g^2*(‖x i‖*heights u v i) + if i = j then 8*g*⟪u i,v⟫ else 0 := by
    have hi (y : V) : ⟪x i,y⟫ = ‖x i‖ * ⟪u i,y⟫ := by
      rw [← real_inner_smul_left,← hu.along]
    have hp := norm_pos_iff.mpr (hn i)
    unfold cost rate push heights
    split <;>
      simp only [inner_add_right,inner_sub_right,inner_neg_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,inner_zero_right,hi v,hi (drift v i)] <;>
      field_simp <;> ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),
    Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hb : (∑ i, (‖drift v i‖^2 - ⟪u i,drift v i⟫^2)/‖x i‖) = bend x u v := by
    simp [Fin.sum_univ_succ,bend,drift,heights,idx,hv]
  rw [hb]
  rfl

theorem bend_le (hc : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (he : Transport.Exact x S) (hm : FourMarks S d) (hu : Directions x u)
    (hv : ‖v‖ = 1) (h₀ : ⟪row x 0,v⟫ = 0) (hd : ⟪row x d,v⟫ = 0)
    (ht : 0 < total x u v) (j : Fin 7) :
    bend x u v + 4 * heights u v j / total x u v ≤ 4 * normSum x := by
  have hn := nonzero_of_optimal hc hl
  have hpos : 0 < normSum x :=
    Finset.sum_pos (fun i _ => norm_pos_iff.mpr (hn i)) Finset.univ_nonempty
  let g := ⟪u j,v⟫ / total x u v
  have heq : 8*g*⟪u j,v⟫ - 4*g^2*total x u v =
      4*heights u v j/total x u v := by
    unfold g heights
    field_simp
    ring
  by_contra! h
  let a := (bend x u v + 4 * heights u v j / total x u v)/normSum x
  have hgt : 4 < a := (lt_div_iff₀ hpos).mpr h
  have hmul : a * normSum x = bend x u v + 4 * heights u v j / total x u v :=
    div_mul_cancel₀ _ hpos.ne'
  have htest := acceleration hc hl he hm hv h₀ hd g ((a+4)/2) j (by linarith)
  rw [payment hn hu hv] at htest
  linarith only [htest,h,hmul,heq]

end

end QubitSettings.Seven.Census.Deletion.Ten.Four
