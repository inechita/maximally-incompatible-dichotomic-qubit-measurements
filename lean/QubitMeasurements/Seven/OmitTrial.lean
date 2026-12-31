import QubitMeasurements.Seven.OmitContrast

/-! Necessary scalar conditions for competition in the open band. Each omitted squared deficit is eight times the corresponding coordinate of w. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def data (l : Fin 7 → ℝ) (w : Row) : Gram :=
  ⟨l 0 ^ 2,l 1 ^ 2,l 2 ^ 2,w.x,w.y,w.z⟩
def Row.total (q : Row) := q.x + q.y + q.z
def Gram.trace (g : Gram) := g.a + g.b + g.c
def bodies (l : Fin 7 → ℝ) := l 3 ^ 2 + l 4 ^ 2 + l 5 ^ 2 + l 6 ^ 2

structure Trial (l : Fin 7 → ℝ) (w p q v : Row) (m : ℝ) : Prop where
  floor : ∀ i, 77/1000 ≤ l i
  score : benchmark ≤ ∑ i, l i
  frame : (data l w).trace + bodies l + 2/3*(∑ i, l i)^2 ≤ 3
  lower : 1/10000000 < w.total
  upper : w.total < 149/10000
  small : (data l w).trace < 153/1000
  cost : (data l w).trace - 2*w.total + m ≤ 132403/1000000
  positive : 0 ≤ m
  mass : m = 1 + (data l w).trace + 2*w.total - 2*p.total
  length : bodies l = 1 - p.total
  main : (data l w).det*m = (data l w).bilinear q q
  first : Link (data l w) p q v.x
  second : Link (data l w).turn p.turn q.turn v.y
  third : Link (data l w).turn.turn p.turn.turn q.turn.turn v.z
  u : l 3 ^ 2 + l 4 ^ 2 - l 5 ^ 2 - l 6 ^ 2 = v.x - q.x - w.y - w.z
  t : l 3 ^ 2 + l 5 ^ 2 - l 6 ^ 2 - l 4 ^ 2 = v.y - q.y - w.z - w.x
  r : l 3 ^ 2 + l 6 ^ 2 - l 4 ^ 2 - l 5 ^ 2 = v.z - q.z - w.x - w.y

def omissions (z : Fin 7 → V3) : Row :=
  ⟨-inner ℝ (z 1) (z 2),-inner ℝ (z 2) (z 0),-inner ℝ (z 0) (z 1)⟩
def matched (z : Fin 7 → V3) : Row :=
  ⟨inner ℝ (z 0) (P z),inner ℝ (z 1) (Q z),inner ℝ (z 2) (T z)⟩
def shared (z : Fin 7 → V3) := dots (z 0) (z 1) (z 2) (common z)
def pairs (z : Fin 7 → V3) := dots (z 0+P z) (z 1+Q z) (z 2+T z) (common z)

theorem total_paid (z : Fin 7 → V3) : (omissions z).total = D z := by
  simp only [omissions,Row.total,D,sub_eq_add_neg]

theorem reduce {z : Fin 7 → V3} (h : Omissions.Input z) (hl : benchmark ≤ normSum z) :
    Trial (fun i => ‖z i‖) (omissions z) (matched z) (shared z) (pairs z) (‖common z‖^2) := by
  have he := envelope h hl
  refine ⟨minimum h.frame hl,hl,?_,?_,?_,he.2.2,?_,sq_nonneg _,?_,body_square h,?_,
    link (face0 h) (face1 h) (face2 h) (body h).u,
    link (face1 h) (face2 h) (face0 h) (next_row h),
    link (face2 h) (face0 h) (face1 h) (body h).w,
    contrast0 h,contrast1 h,contrast2 h⟩
  · simpa [Gram.trace,data,bodies,normSum,Bound,Fin.sum_univ_succ,add_assoc] using h.frame
  · rw [total_paid]
    exact lt_of_not_ge fun hc => (small_filter h hc).not_ge hl
  · rw [total_paid]
    exact he.2.1
  · rw [total_paid]
    have hb := budget h hl
    rw [sum_norm] at hb
    exact hb
  · rw [total_paid]
    exact mass h
  · have hh := mixed (z 0) (z 1) (z 2) (common z) (common z)
    rw [real_inner_self_eq_norm_sq] at hh
    exact hh

end

end QubitSettings.Seven.Census.Thirteen.Omissions
