import QubitMeasurements.Seven.OmitUnit

/-! Package the three faces so cyclic estimates keep their original omitted deficits and pair products. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Block (A B C U V W : V3) (d e f R : ℝ) : Prop where
  first : Face A B C U d
  second : Face B C A V e
  third : Face C A B W f
  trace : ‖A‖^2+‖B‖^2+‖C‖^2 ≤ 138403/1000000
  small : d+e+f ≤ 3/1000
  x : 1 ≤ 11*‖A‖
  y : 1 ≤ 11*‖B‖
  z : 1 ≤ 11*‖C‖
  xy : 1 ≤ R*(‖A‖*‖B‖)
  yz : 1 ≤ R*(‖B‖*‖C‖)
  zx : 1 ≤ R*(‖C‖*‖A‖)
  scale : 11 ≤ R
  cap : R ≤ 47

variable {A B C U V W : V3} {d e f R : ℝ} {x : Fin 7 → V3}

theorem Zone.block (h : Zone x) :
    Block (x 0) (x 1) (x 2) (P x) (Q x) (T x)
      (-inner ℝ (x 1) (x 2)) (-inner ℝ (x 2) (x 0)) (-inner ℝ (x 0) (x 1)) 47 := by
  obtain ⟨hm,hl⟩ := h.sum
  unfold S at hm hl
  unfold lengths at hl
  have hs := h.small
  unfold D at hs
  have hx := control_lengths hm hl
  have hy := control_lengths (a:=‖x 1‖) (b:=‖x 2‖) (c:=‖x 0‖)
    (by linarith only [hm]) (by linarith only [hl])
  have hz := control_lengths (a:=‖x 2‖) (b:=‖x 0‖) (c:=‖x 1‖)
    (by linarith only [hm]) (by linarith only [hl])
  exact ⟨face0 h.input,face1 h.input,face2 h.input,hm,by linarith only [hs],
    hx.1,hy.1,hz.1,hx.2.2,hy.2.2,hz.2.2,by norm_num,le_rfl⟩

theorem Block.turn (h : Block A B C U V W d e f R) : Block B C A V W U e f d R :=
  ⟨h.second,h.third,h.first,by linarith only [h.trace],by linarith only [h.small],
    h.y,h.z,h.x,h.yz,h.zx,h.xy,h.scale,h.cap⟩

theorem Block.near (h : Block A B C U V W d e f R) (x y z : ℝ) :
    |‖combination (axis A) (axis B) (axis C) x y z‖^2 - (x^2+y^2+z^2)| ≤
      R*(d+e+f)*(x^2+y^2+z^2) := by
  rw [mul_add R,mul_add R]
  exact unit_bounds (axis_unit h.x) (axis_unit h.y) (axis_unit h.z)
    (axis_bound h.y h.z h.first.paid.le h.yz h.first.angle)
    (axis_bound h.z h.x h.second.paid.le h.zx h.second.angle)
    (axis_bound h.x h.y h.third.paid.le h.xy h.third.angle) x y z

theorem Block.regular (h : Block A B C U V W d e f R) :
    Stable (axis A) (axis B) (axis C) (1-R*(d+e+f)) := by
  intro x y z
  linarith only [(abs_le.mp (h.near x y z)).1]

theorem Block.gap (h : Block A B C U V W d e f R) :
    859/1000 ≤ 1-R*(d+e+f) := by
  have hn : 0 ≤ d+e+f := by linarith only [h.first.paid,h.second.paid,h.third.paid]
  linarith only [mul_le_mul h.cap h.small hn (by norm_num : (0:ℝ) ≤ 47)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
