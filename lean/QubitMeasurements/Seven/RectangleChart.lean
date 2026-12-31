import QubitMeasurements.Seven.RectangleDeletion

/-! Reorder to expose six reference triangles. The four additional rows are A+C−M, A+L−M, A+B−N and A−C+L. In particular the mixed term in the body square has positive sign. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Omissions

def shuffle : Equiv.Perm (Fin 7) :=
  ⟨![1,2,4,6,0,5,3],![4,0,1,6,2,5,3],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

def reorder (x : Fin 7 → V3) (i : Fin 7) := x (shuffle i)

def refs (w : Fin 10 → ℝ) := w 4+w 0+w 3+w 5+w 6+w 8
def extra (w : Fin 10 → ℝ) := w 1+w 7+w 9
def total (w : Fin 10 → ℝ) := extra w+w 2

structure Chart (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  plus : ‖∑ i, x i‖^2 = 1
  h01 : inner ℝ (x 0) (x 1) = -w 7
  h02 : inner ℝ (x 0) (x 2) = -w 1 + w 9
  h03 : inner ℝ (x 0) (x 3) = w 4
  h04 : inner ℝ (x 0) (x 4) = -w 2 - w 4 - w 9
  h05 : inner ℝ (x 0) (x 5) = w 0 + w 1 + w 2
  h06 : inner ℝ (x 0) (x 6) = w 0 + w 7
  h12 : inner ℝ (x 1) (x 2) = 0
  h13 : inner ℝ (x 1) (x 3) = w 3
  h14 : inner ℝ (x 1) (x 4) = w 5
  h15 : inner ℝ (x 1) (x 5) = -w 3
  h16 : inner ℝ (x 1) (x 6) = w 5 + w 7
  h23 : inner ℝ (x 2) (x 3) = w 6
  h24 : inner ℝ (x 2) (x 4) = w 8 + w 9
  h25 : inner ℝ (x 2) (x 5) = w 1 + w 8
  h26 : inner ℝ (x 2) (x 6) = -w 6
  h34 : inner ℝ (x 3) (x 4) = w 4
  h35 : inner ℝ (x 3) (x 5) = w 3
  h36 : inner ℝ (x 3) (x 6) = w 6
  h45 : inner ℝ (x 4) (x 5) = w 2 - w 8
  h46 : inner ℝ (x 4) (x 6) = -w 5
  h56 : inner ℝ (x 5) (x 6) = -w 0

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem reorder_sum (x : Fin 7 → V3) : normSum (reorder x) = normSum x := by
  exact Equiv.sum_comp shuffle (fun i => ‖x i‖)

theorem Input.chart (h : Input x w) : Chart (reorder x) w := by
  have g := h.gram
  constructor
  · have he := (h.pattern 0).mpr (by decide +kernel)
    have hw : Slack.word 0 = 1 := by decide +kernel
    unfold Slack.deficit at he
    simp only [hw,Pi.one_apply,one_smul] at he
    have hr : ∑ i, reorder x i = ∑ i, x i := Equiv.sum_comp shuffle x
    rw [hr]
    exact (sub_eq_zero.mp he).symm
  · exact g.g12
  · exact g.g14
  · exact g.g16
  · exact (real_inner_comm _ _).trans g.g01
  · exact g.g15
  · exact g.g13
  · exact g.g24
  · exact g.g26
  · exact (real_inner_comm _ _).trans g.g02
  · exact g.g25
  · exact g.g23
  · exact g.g46
  · exact (real_inner_comm _ _).trans g.g04
  · exact g.g45
  · exact (real_inner_comm _ _).trans g.g34
  · exact (real_inner_comm _ _).trans g.g06
  · exact (real_inner_comm _ _).trans g.g56
  · exact (real_inner_comm _ _).trans g.g36
  · exact g.g05
  · exact g.g03
  · exact (real_inner_comm _ _).trans g.g35

theorem Chart.common_sq (h : Chart x w) : ‖common x‖^2 = Tb x - 2*refs w + 2*w 2 := by
  simp only [common,norm_sub_sq_real,inner_sub_left,Tb,refs,h.h34,h.h35,h.h36,h.h45,h.h46,h.h56]
  ring

theorem Chart.trace (h : Chart x w) :
    S x + Tb x + 2*(refs w + total w) = 1 := by
  have he := h.plus
  have hv : ∑ i, x i = x 0+x 1+x 2+x 3+x 4+x 5+x 6 := by
    simp [Fin.sum_univ_succ,add_assoc]
  rw [hv] at he
  simp only [norm_add_sq_real,inner_add_left,h.h01,h.h02,h.h03,h.h04,h.h05,h.h06,h.h12,h.h13,h.h14,h.h15,h.h16,h.h23,h.h24,h.h25,h.h26,h.h34,h.h35,h.h36,h.h45,h.h46,h.h56] at he
  unfold S Tb refs total extra
  linarith only [he]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
