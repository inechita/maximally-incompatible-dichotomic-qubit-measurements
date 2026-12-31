import QubitMeasurements.Seven.OmitSigns

/-! The total projection test is polynomial in the Gram data and the proposed total. All omitted denominators have positive sign. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def Gram.shifted (g : Gram) : ℝ := g.linear 0
def Gram.weight (g : Gram) := g.turn.area*g.turn.turn.area
def Gram.square (g : Gram) := g.weight^2*(g.det*g.slack)
def Gram.target (g : Gram) (s : ℝ) :=
  g.area*g.weight*s + g.weight*g.shifted +
    g.turn.weight*g.turn.shifted + g.turn.turn.weight*g.turn.turn.shifted
def SumTest (g : Gram) (s : ℝ) : Prop :=
  Three g.square g.turn.square g.turn.turn.square (g.target s)

theorem Sheet.scaled {g : Gram} {p : ℝ} (hp : Sheet g p) :
    (g.weight*g.linear p)^2 = g.square := by
  rw [mul_pow,hp.root]
  rfl

theorem sum_test_iff {g : Gram} {p : Row} (x : Sheet g p.x) (y : Sheet g.turn p.y)
    (z : Sheet g.turn.turn p.z) (s : ℝ) :
    SumTest g s ↔ p.total = s := by
  have hx : 0 < g.weight := mul_pos y.area z.area
  have hy : 0 < g.turn.weight := mul_pos z.area x.area
  have hz : 0 < g.turn.turn.weight := mul_pos x.area y.area
  have he : g.weight*g.linear p.x + g.turn.weight*g.turn.linear p.y +
      g.turn.turn.weight*g.turn.turn.linear p.z - g.target s =
      g.area*g.weight*(p.total-s) := by
    simp only [Gram.target,Gram.weight,Gram.shifted,Gram.linear,Gram.turn,Row.total]
    ring
  unfold SumTest
  rw [three_iff (mul_pos hx x.signed).le (mul_pos hy y.signed).le (mul_pos hz z.signed).le
    x.scaled y.scaled z.scaled,← sub_eq_zero,he,mul_eq_zero,
    or_iff_right (mul_pos x.area hx).ne', sub_eq_zero]

theorem Trial.polynomial {l : Fin 7 → ℝ} {w p q v : Row} {m : ℝ} (h : Trial l w p q v m) :
    SumTest (data l w) (1 - bodies l) :=
  (sum_test_iff (p:=p) h.first.sheet h.second.sheet h.third.sheet _).mpr
    (by linarith only [h.length])

end

end QubitSettings.Seven.Census.Thirteen.Omissions
