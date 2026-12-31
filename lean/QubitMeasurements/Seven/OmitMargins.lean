import QubitMeasurements.Seven.OmitReserve

/-! The diagonal and mixed coefficients have explicit rational square certificates. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

structure Limits (a b c : ℝ) : Prop where
  x : 1 ≤ 11*a
  y : 1 ≤ 11*b
  z : 1 ≤ 11*c
  xy : 1 ≤ 47*(a*b)
  yz : 1 ≤ 47*(b*c)
  zx : 1 ≤ 47*(c*a)
  trace : a^2+b^2+c^2 ≤ 138403/1000000
  top : a ≤ 31/100
  top' : b ≤ 31/100
  top'' : c ≤ 31/100

variable {a b c : ℝ}

theorem Limits.turn (h : Limits a b c) : Limits b c a :=
  ⟨h.y,h.z,h.x,h.yz,h.zx,h.xy,by linarith only [h.trace],h.top',h.top'',h.top⟩

theorem Limits.sum (h : Limits a b c) : a+b ≤ 153/10*(a*b) := by
  linarith only [mul_nonneg (sub_nonneg.mpr h.x) (sub_nonneg.mpr h.y),h.xy]

def diagonal (a b c : ℝ) := 109/100*(b+c)+1295/1000*a*(b^2+c^2)
def offdiag (a b _c : ℝ) := (255/100*b+155/1000)*a+(255/100*a+155/1000)*b

theorem Limits.diag (h : Limits a b c) :
    diagonal a b c+40/1000*(b^2+c^2) <
      675/1000*(81/100-63/100*a)^2 + 1000/3*reserve a b c*(b*c)^2 := by
  have ha : 0 ≤ a := by linarith only [h.x]
  have hu : a*(b^2+c^2) ≤ 199/10000 := by
    linarith only [mul_le_mul_of_nonneg_left h.trace ha,
      mul_nonneg (show 0 ≤ a+43/100 by linarith only [ha]) (sq_nonneg (a-215/1000)),ha]
  have hh := reserve_diag (a:=a) h.yz
  unfold squares at hh
  unfold diagonal
  linarith only [hu,h.trace,hh,sq_nonneg a,sq_nonneg (a-26/100),
    sq_nonneg (a-262/1000),sq_nonneg (b+c-346/1000),sq_nonneg (b+c-35/100),sq_nonneg (b-c)]

theorem Limits.mix (h : Limits a b c) :
    offdiag a b c + 8/100*c^2 ≤ 25/100*(a+b) +
      1000/3*(reserve a b c+reserve b c a)*(b*c)*(c*a) := by
  have ha : 0 ≤ a := by linarith only [h.x]
  have hb : 0 ≤ b := by linarith only [h.y]
  have hs : a+b ≤ 53/100 := by
    linarith only [h.trace,sq_nonneg (a-b),sq_nonneg c,sq_nonneg (a+b-53/100)]
  have hxy : 75/10*(a*b) ≤ a+b := by
    linarith only [mul_le_mul_of_nonneg_right hs (add_nonneg ha hb),sq_nonneg (a-b),mul_nonneg ha hb]
  have h0 := reserve_floor a b c
  have h1 := reserve_floor b c a
  unfold squares at h0 h1
  have h2 : 766/1000 +86*(c-1925/10000)^2 ≤ reserve a b c+reserve b c a := by
    linarith only [h0,h1,sq_nonneg (a-218/1000),sq_nonneg (a-1925/10000),
      sq_nonneg (b-218/1000),sq_nonneg (b-1925/10000)]
  have hy : 0 ≤ c-1/11 := by linarith only [h.z]
  have hp : 44/10 + 376/100*c^2 ≤ 1000/3*(766/1000 +86*(c-1925/10000)^2)*c^2 := by
    linarith only [sq_nonneg ((c-1/11)*(c-1/11-6/100)),sq_nonneg (c-1/11),
      mul_nonneg hy (sq_nonneg (c-1/11-1/10)),hy]
  unfold offdiag
  linarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg ha hb) (sq_nonneg c)),
    hxy,mul_le_mul_of_nonneg_right h.xy (sq_nonneg c),mul_nonneg ha hb]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
