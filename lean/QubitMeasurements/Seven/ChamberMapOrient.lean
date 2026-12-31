import QubitMeasurements.Seven.ChamberMapPacket

/-! The four sign tests on each ordered quadruple follow from the same determinant identity at its four pivots. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

set_option maxHeartbeats 2000000 in
theorem pivot (p a b c d : E) :
    det p a c * det a b d = det p a d * det a b c + det p a b * det a c d := by
  unfold det
  ring

theorem det_cycle (x y z : E) : det z x y = det x y z := by
  rw [det_first x z y,det_swap x y z,neg_neg]

theorem packet_signs {v : Cols} (hn : Normal v) : Packets (sign v) := by
  intro a b c d ha hab hbc hcd
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have ab := hn a b ha hab
  have ac := hn a c ha (hab.trans hbc)
  have ad := hn a d ha ((hab.trans hbc).trans hcd)
  have bc := hn b c hb hbc
  have bd := hn b d hb (hbc.trans hcd)
  have cd := hn c d hc hcd
  refine ⟨between_of_pos ad ac ab (pivot (v 0) (v a) (v b) (v c) (v d)),
    between_of_pos bd bc ab ?_,between_of_pos cd bc ac ?_,between_of_pos cd bd ad ?_⟩
  · have e := pivot (v 0) (v b) (v a) (v c) (v d)
    rw [det_first (v a) (v b) (v d),det_first (v a) (v b) (v c),det_swap (v 0) (v a) (v b)] at e
    linarith only [e]
  · have e := pivot (v 0) (v c) (v a) (v b) (v d)
    rw [det_swap (v 0) (v b) (v c),det_first (v a) (v c) (v d),det_cycle (v a) (v b) (v c),
      det_swap (v 0) (v a) (v c),det_first (v b) (v c) (v d)] at e
    linarith only [e]
  · have e := pivot (v 0) (v d) (v a) (v b) (v c)
    rw [det_swap (v 0) (v b) (v d),det_cycle (v a) (v c) (v d),det_swap (v 0) (v c) (v d),
      det_cycle (v a) (v b) (v d),det_swap (v 0) (v a) (v d),det_cycle (v b) (v c) (v d)] at e
    linarith only [e]

end QubitSettings.Seven.Census.Arrangement
