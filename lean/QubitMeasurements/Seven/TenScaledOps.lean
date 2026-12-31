import QubitMeasurements.Seven.TenScaled
import QubitMeasurements.Seven.TenJPlan

namespace QubitSettings.Seven.Census.Deletion.Ten.Tensor
open Hexagon.Joint.FlowCube
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def Form.n (n : ℕ) := Form.rat n 1
def Form.neg (x : Form) := (Form.rat (-1) 1).mul x
def Form.sub (x y : Form) := x.add y.neg
def Form.div (x : Form) (n : ℕ) := x.mul (.rat 1 n)
def Form.sq (x : Form) := x.mul x

variable {p : P} {x y : Form} {a b : ℝ}

theorem nat (p : P) (n : ℕ) : Rep p (.n n) n := by
  simpa only [Int.cast_natCast,Nat.cast_one,div_one,Form.n] using rat p n (d:=1) Nat.zero_lt_one

theorem Rep.neg (h : Rep p x a) : Rep p x.neg (-a) := by
  simpa only [Form.neg,Int.cast_neg,Int.cast_one,Nat.cast_one,div_one,neg_one_mul] using
    (rat p (-1) (d:=1) Nat.zero_lt_one).mul h

theorem Rep.sub (h : Rep p x a) (g : Rep p y b) : Rep p (x.sub y) (a-b) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Rep.div (h : Rep p x a) (n : ℕ) (hn : 0 < n) : Rep p (x.div n) (a/n) := by
  simpa only [Form.div,Int.cast_one,div_eq_mul_inv,one_mul] using h.mul (rat p 1 hn)

theorem Rep.sq (h : Rep p x a) : Rep p x.sq (a^2) := by
  rw [pow_two]
  exact h.mul h

def Form.ofQ (q : ℚ) := Form.rat q.num q.den

theorem rational (p : P) (q : ℚ) : Rep p (.ofQ q) q := by
  simpa only [Rat.cast_def q,Form.ofQ] using rat p q.num q.den_pos

def axis (d : D) (l h : ℚ) : Form :=
  ((Form.ofQ l).mul ⟨d,1,.val 1⟩).add ((Form.ofQ h).mul ⟨d,1,.atom d 1⟩)

theorem axis_rep (p : P) (d : D) (l h : ℚ) :
    Rep p (axis d l h) (↑l*basis p d zero + ↑h*basis p d d) := by
  have h₀ : Rep p ⟨d,1,.val 1⟩ (basis p d zero) := by
    refine ⟨Nat.zero_lt_one,?_⟩
    simpa only [Nat.cast_one,Int.cast_one,Code.val] using
      atom p (d:=d) (e:=zero) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ 1
  have h₁ : Rep p ⟨d,1,.atom d 1⟩ (basis p d d) := by
    refine ⟨Nat.zero_lt_one,?_⟩
    simpa only [Nat.cast_one,Int.cast_one,Code.val] using
      atom p (d:=d) (e:=d) ⟨le_rfl,le_rfl,le_rfl⟩ 1
  exact ((rational p l).mul h₀).add ((rational p h).mul h₁)

theorem parameter {l h a : ℝ} (hl : l ≤ a) (hh : a ≤ h) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ l*(1-t)+h*t=a := by
  rcases (hl.trans hh).eq_or_lt with e|e
  · exact ⟨0,le_rfl,zero_le_one,by simp [hl.antisymm (hh.trans e.ge)]⟩
  have ep := sub_pos.mpr e
  refine ⟨(a-l)/(h-l),div_nonneg (sub_nonneg.mpr hl) ep.le,
    (div_le_one ep).mpr (sub_le_sub_right hh _),?_⟩
  field_simp;ring

theorem chart {k r w : ℝ} {c : Box} (h : c.InBox k r w) :
    ∃ p : P, Rep p (axis dk c.k c.K) k ∧ Rep p (axis dr c.r c.R) r ∧
    Rep p (axis dw c.w c.W) w := by
  obtain ⟨k0,k1,r0,r1,w0,w1⟩ := h
  obtain ⟨i,i0,i1,ei⟩ := parameter k0 k1
  obtain ⟨j,j0,j1,ej⟩ := parameter r0 r1
  obtain ⟨u,u0,u1,eu⟩ := parameter w0 w1
  let q : P := ⟨i,j,u,i0,i1,j0,j1,u0,u1⟩
  refine ⟨q,?_,?_,?_⟩
  · rw [← ei]
    simpa [basis,dk,zero,q] using axis_rep q dk c.k c.K
  · rw [← ej]
    simpa [basis,dr,zero,q] using axis_rep q dr c.r c.R
  · rw [← eu]
    simpa [basis,dw,zero,q] using axis_rep q dw c.w c.W

end QubitSettings.Seven.Census.Deletion.Ten.Tensor
