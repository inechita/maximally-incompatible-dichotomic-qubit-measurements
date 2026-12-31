import QubitMeasurements.Seven.SplitGramJoint

/-! Two coupled bilinear equations. A positive solution is unique under a signed coefficient test. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def Balance (a b c d p q : ℝ) := a + b*p = q*(c+d*p)

variable {a b c d A B C D p q r s : ℝ}

theorem Balance.fall (h : Balance a b c d p q) (k : Balance a b c d r s)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hp : 0 < p) (hpr : p < r) (hqs : q ≤ s) : p*s < r*q := by
  unfold Balance at h k
  have eq : c*(r*q-p*s) = (r-p)*a + d*r*p*(s-q) := by
    linear_combination p*k - r*h
  have hr := hp.trans hpr
  have hl := mul_pos (sub_pos.mpr hpr) ha
  have hn := mul_nonneg (mul_pos (mul_pos hd hr) hp).le (sub_nonneg.mpr hqs)
  exact sub_pos.mp (pos_of_mul_pos_right (eq.symm ▸ add_pos_of_pos_of_nonneg hl hn :
    0 < c*(r*q-p*s)) hc.le)

theorem Balance.line (h : Balance a b c d p q) (k : Balance A B C D q p) :
    (b*D+d*C)*p + a*D = (B*d+D*c)*q + A*d := by
  unfold Balance at h k
  linear_combination D*h - d*k

theorem Balance.unique (h : Balance a b c d p q) (k : Balance A B C D q p)
    (h' : Balance a b c d r s) (k' : Balance A B C D s r)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hA : 0 < A) (hC : 0 < C) (hD : 0 < D)
    (hl : 0 < b*D+d*C) (ht : 0 < B*d+D*c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    p = r ∧ q = s := by
  have line := h.line k
  have line' := h'.line k'
  rcases lt_trichotomy p r with hpr | hpr | hpr
  · have hqs : q < s := by
      apply lt_of_mul_lt_mul_left _ ht.le
      linarith only [line,line',mul_lt_mul_of_pos_left hpr hl]
    exfalso
    linarith only [h.fall h' ha hc hd hp hpr hqs.le,k.fall k' hA hC hD hq hqs hpr.le]
  · refine ⟨hpr,mul_left_cancel₀ ht.ne' ?_⟩
    rw [hpr] at line
    linarith only [line,line']
  · have hqs : s < q := by
      apply lt_of_mul_lt_mul_left _ ht.le
      linarith only [line,line',mul_lt_mul_of_pos_left hpr hl]
    exfalso
    linarith only [h'.fall h ha hc hd hr hpr hqs.le,k'.fall k hA hC hD hs hqs hpr.le]

theorem Balance.quadratic (h : Balance a b c d p q) (k : Balance A B C D q p) :
    (b*D+d*C)*p^2 + (c*C+D*a-A*d-B*b)*p = A*c+B*a := by
  unfold Balance at h k
  linear_combination (D*p-B)*h - (c+d*p)*k

theorem Balance.lift_root (h : Balance a b c d p q)
    (hc : 0 < c) (hd : 0 < d) (hp : 0 < p)
    (hk : (b*D+d*C)*p^2 + (c*C+D*a-A*d-B*b)*p = A*c+B*a) :
    Balance A B C D q p := by
  unfold Balance at h ⊢
  apply mul_left_cancel₀ (add_pos hc (mul_pos hd hp)).ne'
  linear_combination (D*p-B)*h - hk

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
