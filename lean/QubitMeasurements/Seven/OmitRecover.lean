import QubitMeasurements.Seven.OmitSum

/-! Recover all auxiliary rows from the lengths and the three omitted deficits. Rank and orientation are supplied by each sheet. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def Gram.chosen (g : Gram) : ℝ := (Real.sqrt (g.det*g.slack) - g.shifted)/g.area
def Gram.marks (g : Gram) : Row := ⟨g.chosen,g.turn.chosen,g.turn.turn.chosen⟩

def Gram.edge (g : Gram) (p : Row) : ℝ :=
  g.bilinear (g.turn.u p.y).turn.turn (g.turn.turn.u p.z).turn / g.det

def Gram.edges (g : Gram) (p : Row) : Row :=
  ⟨g.edge p,g.turn.edge p.turn,g.turn.turn.edge p.turn.turn⟩

def solved (l : Fin 7 → ℝ) (w v : Row) : Row :=
  ⟨v.x - w.y - w.z - (l 3 ^ 2 + l 4 ^ 2 - l 5 ^ 2 - l 6 ^ 2),
    v.y - w.z - w.x - (l 3 ^ 2 + l 5 ^ 2 - l 6 ^ 2 - l 4 ^ 2),
    v.z - w.x - w.y - (l 3 ^ 2 + l 6 ^ 2 - l 4 ^ 2 - l 5 ^ 2)⟩

def sharedMass (l : Fin 7 → ℝ) (w : Row) :=
  (data l w).trace + 2*w.total + 2*bodies l - 1

theorem Sheet.choose {g : Gram} {a : ℝ} (h : Sheet g a) : g.chosen = a := by
  unfold Gram.chosen
  rw [← h.root,Real.sqrt_sq h.signed.le,div_eq_iff h.area.ne']
  unfold Gram.shifted Gram.linear
  ring

theorem Link.resolve {g : Gram} {p q : Row} {v : ℝ} (h : Link g p q v) :
    g.edge p = v := by
  unfold Gram.edge
  rw [← h.pair,div_eq_iff h.sheet.rank.ne',mul_comm]

variable {l : Fin 7 → ℝ} {w p q v : Row} {m : ℝ}

theorem Trial.values (h : Trial l w p q v m) :
    (data l w).marks = p ∧ (data l w).edges p = v ∧ solved l w v = q ∧ sharedMass l w = m := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Gram.marks
    rw [h.first.sheet.choose,h.second.sheet.choose,h.third.sheet.choose]
    rfl
  · unfold Gram.edges
    rw [h.first.resolve,h.second.resolve,h.third.resolve]
  · change _ = Row.mk q.x q.y q.z
    unfold solved
    congr 1 <;> linarith only [h.u,h.t,h.r]
  · unfold sharedMass
    linarith only [h.mass,h.length]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
