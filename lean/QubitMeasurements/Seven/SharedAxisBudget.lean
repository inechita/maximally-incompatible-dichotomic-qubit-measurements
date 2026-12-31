import QubitMeasurements.Seven.SharedAxisBasis

/-! Exact trace-minimizing face and coupled full and merged frame bounds. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


/-- For a fixed sum the least trace occurs precisely at equal lengths. -/
theorem trace_face (a b c d e : ℝ) :
    let r := a+b+c+d+e
    let S := a^2+b^2+c^2+d^2+e^2
    r^2 ≤ 5*S ∧ (r^2 = 5*S ↔ a=b ∧ a=c ∧ a=d ∧ a=e) := by
  dsimp only
  have h : 5*(5*(a^2+b^2+c^2+d^2+e^2) - (a+b+c+d+e)^2) =
      (5*a-(a+b+c+d+e))^2 + (5*b-(a+b+c+d+e))^2 + (5*c-(a+b+c+d+e))^2 +
      (5*d-(a+b+c+d+e))^2 + (5*e-(a+b+c+d+e))^2 := by ring
  have p := sq_nonneg (5*a-(a+b+c+d+e))
  have q := sq_nonneg (5*b-(a+b+c+d+e))
  have u := sq_nonneg (5*c-(a+b+c+d+e))
  have v := sq_nonneg (5*d-(a+b+c+d+e))
  have w := sq_nonneg (5*e-(a+b+c+d+e))
  refine ⟨by linarith only [h,p,q,u,v,w],?_,?_⟩
  · intro he
    have z (y : ℝ) (hy : (5*y-(a+b+c+d+e))^2 ≤ 0) : 5*y = a+b+c+d+e :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hy (sq_nonneg _)))
    have x := z a (by linarith only [he,h,q,u,v,w])
    exact ⟨by linarith only [x,z b (by linarith only [he,h,p,u,v,w])],
      by linarith only [x,z c (by linarith only [he,h,p,q,v,w])],
      by linarith only [x,z d (by linarith only [he,h,p,q,u,w])],
      by linarith only [x,z e (by linarith only [he,h,p,q,u,v])]⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    ring

/-- The weighted face retains the two side lengths even away from equality. -/
theorem side_cost (a b c d e : ℝ) :
    6*(a+b+c+d+e)^2 ≤ 13*(2*(a^2+b^2+(c^2+d^2)+e^2)+(c^2+d^2)) := by
  let r := a+b+c+d+e
  have h : 13*(13*(2*(a^2+b^2+(c^2+d^2)+e^2)+(c^2+d^2))-6*r^2) =
      2*(13*a-3*r)^2+2*(13*b-3*r)^2+3*(13*c-2*r)^2+3*(13*d-2*r)^2+
      2*(13*e-3*r)^2 := by unfold r; ring
  change 6*r^2 ≤ _
  linarith only [h,sq_nonneg (13*a-3*r),sq_nonneg (13*b-3*r),sq_nonneg (13*c-2*r),
    sq_nonneg (13*d-2*r),sq_nonneg (13*e-3*r)]

theorem span_short {c b S r : ℝ}
    (hs : S + c^2 + b^2 ≤ 568/1000)
    (hr : 191/100 ≤ c+b+r) (hc : r^2 ≤ 5*S) : c+b < 1 := by
  linarith only [hs,hr,hc,sq_nonneg (r-1),sq_nonneg (c-1/2),sq_nonneg (b-1/2)]

/-- Rational upper envelope of the merged budget. The bound on the
chord loss is valid even at the orthogonality boundary. -/
theorem chord_loss {l m r S k c : ℝ} (hl : 0 < l) (hm : 0 ≤ m)
    (hs : 0 ≤ k) (hc : 0 < c) (el : l < 1)
    (em : m^2 = l^2-2*(k*(c*l))) (ho : l^2 ≤ 2*m^2)
    (hr : 191/100 ≤ l+r) (hb : S + m^2 + 2/3*(m+r)^2 ≤ 3) :
    S ≤ 568/1000-l^2+(2*l+3)*c*k := by
  have ha : m ≤ l := by
    nlinarith only [em,hm,hl,mul_nonneg hs (mul_pos hc hl).le]
  have hd : 7*l ≤ 10*m := by nlinarith only [hm,hl,ho]
  have hh : (4*(191/100)-2*(l-m))*l ≤ 9*l - 9/2*(l-m) := by
    linarith only [hl,hd,mul_nonneg hl.le (sub_nonneg.mpr ha)]
  have hp := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ha)
  have ht : (191/100-(l-m))^2 ≤ (m+r)^2 :=
    pow_le_pow_left₀ (by linarith only [hm,el]) (by linarith only [hr]) 2
  have hu : S + m^2 + 2/3*(191/100-(l-m))^2 ≤ 3 := by linarith only [ht,hb]
  apply le_of_mul_le_mul_left _ hl
  linarith only [hp,hl,em,mul_le_mul_of_nonneg_left hu hl.le,
    congrArg (fun z : ℝ => l*z) em]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
