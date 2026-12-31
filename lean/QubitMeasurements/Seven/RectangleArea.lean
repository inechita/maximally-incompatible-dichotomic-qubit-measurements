import QubitMeasurements.Seven.RectangleFilter

/-! The transverse split fixes the squared area of the final pair. Keep the test polynomial by multiplying by ‖D₁‖². -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.area_pair (h : Input x w) :
    baseSq x * (‖x 5‖*‖x 6‖)^2 = w 3^2*(baseSq x + widthSq x) := by
  have hm : widthSq x = ‖x 5‖^2 + ‖x 6‖^2 + 2*w 3 := by
    rw [widthSq,axis,norm_add_sq_real,h.gram.g56]
    ring
  have hL := h.split_ratio.1
  have hR := h.split_ratio.2
  have hs := h.split_sq
  have ht := h.mass_pos
  have ha : splitMass w * (‖x 5‖^2+w 3) = alpha w*widthSq x := by
    apply mul_left_cancel₀ ht.ne'
    linear_combination hL
  have hb : splitMass w * (‖x 6‖^2+w 3) = w 6*widthSq x := by
    apply mul_left_cancel₀ ht.ne'
    linear_combination hR
  have hh : baseSq x * (‖x 5‖^2+w 3) * (‖x 6‖^2+w 3) =
      w 3*(baseSq x+w 3)*widthSq x := by
    apply mul_left_cancel₀ (pow_pos ht 2).ne'
    linear_combination
      baseSq x*splitMass w*(‖x 6‖^2+w 3)*ha +
      baseSq x*alpha w*widthSq x*hb - widthSq x*hs
  linear_combination hh + baseSq x*w 3*hm

def firstFive (x : Fin 7 → V3) := pairSum x + ‖x 2‖ + ‖x 3‖ + ‖x 4‖
def room (x : Fin 7 → V3) := benchmark-firstFive x
def delta (x : Fin 7 → V3) := room x^2-widthSq x

def PairPass (x : Fin 7 → V3) (w : Fin 10 → ℝ) :=
  0 < room x ∧ 0 < delta x ∧
    4*w 3^2*widthSq x < baseSq x*delta x*(delta x+4*w 3)

theorem Input.pair_pass (h : Input x w) (hp : PairPass x w) : normSum x < benchmark := by
  obtain ⟨hu,hd,he⟩ := hp
  have hh : 2*(‖x 5‖*‖x 6‖) < delta x + 2*w 3 := by
    have hk : (2*(‖x 5‖*‖x 6‖))^2 < (delta x + 2*w 3)^2 := by
      apply lt_of_mul_lt_mul_left _ h.d_sq.le
      change baseSq x*_ < baseSq x*_
      linarith only [he,h.area_pair]
    exact lt_of_not_ge fun hv =>
      hk.not_ge (pow_le_pow_left₀ (by linarith only [hd,h.positive.2.1]) hv 2)
  have hs : (‖x 5‖+‖x 6‖)^2 < room x^2 := by
    unfold delta widthSq axis at hh
    rw [norm_add_sq_real,h.gram.g56] at hh
    linarith only [hh]
  have hy := lt_of_not_ge fun hv => hs.not_ge (pow_le_pow_left₀ hu.le hv 2)
  unfold room firstFive pairSum at hy
  simp [normSum,Fin.sum_univ_succ]
  linarith only [hy]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
