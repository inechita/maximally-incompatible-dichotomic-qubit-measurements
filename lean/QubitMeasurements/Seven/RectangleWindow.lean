import QubitMeasurements.Seven.RectangleSpread

/-! A direct vector bound, the projection of a vector cell, and the contradiction at an optimizer. All five tested coordinates are computed from the ordered tuple. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

open A4.Boxes

def Envelope (x : Fin 7 → V3) : Prop :=
  pairSum x + ‖x 3‖ + ‖x 4‖ + 3*Real.sqrt (baseSq x + widthSq x)/2 < benchmark

theorem closed_strip (hm : baseSq x + widthSq x ≤ 33/100)
    (hp : pairSum x + ‖x 3‖ + ‖x 4‖ ≤ 1048/1000) : Envelope x := by
  have hh : Real.sqrt (baseSq x + widthSq x) ≤ 575/1000 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith only [hm]
  unfold Envelope benchmark
  linarith only [hp,hh,sqrt_lower]

theorem Input.envelope (h : Input x w) (ht : Envelope x) : normSum x < benchmark := by
  let r := Real.sqrt (baseSq x + widthSq x)
  have hr : r^2 = baseSq x + widthSq x :=
    Real.sq_sqrt (add_nonneg h.d_sq.le h.axis_pos.le)
  have he : r^2 = ‖x 2‖^2 + ‖x 5‖^2 + ‖x 6‖^2 + 2*w 3 := by
    rw [hr,baseSq,widthSq,axis,norm_add_sq_real,h.gram.g56]
    ring
  have hd : 0 < ‖x 2‖ := lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp h.d_sq).symm
  have ha := h.area_pair
  rw [← hr,baseSq] at ha
  have hh := (triple_estimate hd (norm_nonneg _) (norm_nonneg _)
    (Real.sqrt_nonneg _) (h.pos 3) he ha).1
  unfold Envelope pairSum at ht
  simp [normSum,Fin.sum_univ_succ]
  linarith only [hh,ht]

def OnCell (c : Cell) (x : Fin 7 → V3) : Prop :=
  In (baseSq x) c.q ∧ In (widthSq x) c.M ∧
  In (‖x 4‖^2 + inner ℝ (axis x) (x 4)) c.W ∧
  In (inner ℝ (x 4) (x 5)) c.a ∧ In ‖x 1‖ c.b

variable {c : Cell} {e : Evidence}

theorem Input.cover (h : Input x w) (hc : OnCell c x) {l m : ℝ} :
    Covers c (projectState x w l m) := by
  rcases hc with ⟨q,M,W,a,b⟩
  rw [h.triad.ac] at W
  rw [h.gram.g45] at a
  have he : widthSq x = ‖x 5‖^2 + ‖x 6‖^2 + 2*w 3 := by
    rw [widthSq,axis,norm_add_sq_real,h.gram.g56]
    ring
  rw [he] at M
  exact ⟨q,M,W,a,b⟩

theorem Input.cell_balance (h : Input x w) (ok : accepts c e = true) (hc : OnCell c x)
    {l m : ℝ} (hb : Balance x l m) : normSum x ≤ 1909/1000 := by
  rw [← project_score x w l m]
  exact checked_bound ok (h.cover hc) (h.weak hb) h.rankData

theorem Input.cell_strict (h : Input x w) (ok : accepts c e = true) (hc : OnCell c x) :
    normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.cap,rfl⟩) fun ho => ?_
  obtain ⟨l,m,hb⟩ := h.balance ho
  exact rate_lt.not_ge ((benchmark_le_R.trans_eq ho.symm).trans (h.cell_balance ok hc hb))

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
