import QubitMeasurements.Seven.OmitPairControl

/-! Each triangle differs from a unit body direction by half the sum of two paired errors. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def fee0 (x y : Fin 7 → V3) :=
  pairPrice x/8 * ‖paired (y 0) (y 3) (y 4) (y 5) (y 6)‖^2
def fee1 (x y : Fin 7 → V3) :=
  pairPrice x/8 * ‖paired (y 1) (y 3) (y 5) (y 6) (y 4)‖^2
def fee2 (x y : Fin 7 → V3) :=
  pairPrice x/8 * ‖paired (y 2) (y 3) (y 6) (y 4) (y 5)‖^2

variable {x y : Fin 7 → V3}

theorem Competitive.six (h : Competitive x) (y : Fin 7 → V3) :
    fee0 x y+fee1 x y+fee2 x y ≤ sixCost x y := by
  have ha := face0 h.input
  have hb := face1 h.input
  have hc := face2 h.input
  refine add_le_add (add_le_add (h.pair ha hb hc rfl rfl rfl ?_ (y 0) (y 3) (y 4) (y 5) (y 6))
    (h.pair hb hc ha ?_ ?_ ?_ ?_ (y 1) (y 3) (y 5) (y 6) (y 4))) (h.pair hc ha hb ?_ ?_ ?_ ?_ (y 2) (y 3) (y 6) (y 4) (y 5))
  all_goals first | (unfold D; ring) | (unfold S; ring) | (unfold variance; ring) | (unfold Z; ring)

theorem two_vectors (P Q R : V3) {c k : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hu : ‖R+R-(P+Q)‖^2 = 4) :
    k*c ≤ (c+4*k)*(k*‖R‖^2+c/8*‖P‖^2+c/8*‖Q‖^2) := by
  have ha : ‖P+Q‖^2 ≤ 2*(‖P‖^2+‖Q‖^2) := by
    have hb := sq_nonneg ‖P-Q‖
    rw [norm_sub_sq_real] at hb
    rw [norm_add_sq_real]
    linarith only [hb]
  have hh : 4 = 4*‖R‖^2 - 4*inner ℝ R (P+Q) + ‖P+Q‖^2 := by
    conv_lhs => rw [← hu]
    rw [norm_sub_sq_real,norm_add_sq_real R R,inner_add_left,real_inner_self_eq_norm_sq]
    ring
  have he := sq_nonneg ‖(2*k) • R + (c/4) • (P+Q)‖
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at he
  linarith only [he,congrArg (fun v : ℝ => k*c*v) hh,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ c*(c+4*k) by positivity)]

theorem paired_triangle (x : Fin 7 → V3) (B C K L M N : V3) (hl : ‖L‖^2 = 1) :
    57/100*(149/10000)-allowance x ≤
      149/10000*‖B+C-K‖^2 + pairPrice x/8*‖paired B K M N L‖^2 +
      pairPrice x/8*‖paired C K N L M‖^2 := by
  have he : (B+C-K)+(B+C-K)-(paired B K M N L + paired C K N L M) = L+L := by
    unfold paired
    abel
  have hh : ‖L+L‖^2 = 4 := by
    rw [norm_add_sq_real,real_inner_self_eq_norm_sq,hl]
    norm_num
  have ht := two_vectors (paired B K M N L) (paired C K N L M) (B+C-K)
    (price_pos x) (show (0:ℝ)<149/10000 by norm_num) (by rw [he,hh])
  apply le_of_mul_le_mul_left _ (show 0 < pairPrice x + 596/10000 by
    have := price_pos x
    positivity)
  linarith only [ht,price_target x]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
