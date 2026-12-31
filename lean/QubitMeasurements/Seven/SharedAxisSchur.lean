import QubitMeasurements.Seven.SharedAxisOutcome

/-! Schur elimination for two projections onto the chord and the final column. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


/-- A common squared projection cost. The strict sign of the last component
is used before squaring the oriented minor. -/
theorem schur_cost {H M W T d q c p Q : ℝ}
    (hH : 0 < H) (hM : 0 < M) (hW : 0 < W) (hd : 0 < d) (hq : 0 < q)
    (hp : 0 ≤ p) (hQ : Q*H = W^2)
    (ha : H*d^2 + M*q^2 ≤ H*(M*c^2))
    (hb : H*T^2 + M*W^2 ≤ H*M*(1-p))
    (hs : W*d < T*q) :
    T^2 ≤ M*(1-p-Q) ∧ Q*c^2*M < c^2*M-d^2 := by
  have ht : T^2 ≤ M*(1-p-Q) := by
    apply le_of_mul_le_mul_left _ hH
    rw [← hQ] at hb
    linarith only [hb]
  refine ⟨ht,?_⟩
  have hu : T^2 ≤ M*(1-Q) :=
    ht.trans (mul_le_mul_of_nonneg_left (by linarith only [hp]) hM.le)
  have ho := nonneg_of_mul_nonneg_right ((sq_nonneg T).trans hu) hM
  have hT := pos_of_mul_pos_left ((mul_pos hW hd).trans hs) hq.le
  have he : W^2*d^2 < T^2*q^2 := by
    rw [← mul_pow,← mul_pow,sq_lt_sq,abs_of_pos (mul_pos hW hd),abs_of_pos (mul_pos hT hq)]
    exact hs
  have hh := he.trans_le (mul_le_mul_of_nonneg_right hu (sq_nonneg q))
  rw [← hQ] at hh
  apply lt_of_mul_lt_mul_left _ hH.le
  linarith only [hh,mul_le_mul_of_nonneg_left ha ho]

theorem cost_fraction {l c b k t M d K Q : ℝ}
    (hl : 0 < l) (hc : 0 < c) (hm : 0 < M)
    (el : l = c+b) (ek : k*(c*l) = K) (et : t*l = b)
    (em : M = l^2-2*K) (ed : d = c*l-K)
    (hs : Q*c^2*M < c^2*M-d^2) : Q < 2*k*t := by
  have e : (c^2*M-d^2)*l^2 + (d*l-c*M)^2 = 2*K*b*c*M := by
    rw [ed,em,el]
    ring
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ c^2*M*l^2 by positivity)
  calc
    _ < (c^2*M-d^2)*l^2 := by
      linarith only [mul_lt_mul_of_pos_right hs (pow_pos hl 2)]
    _ ≤ 2*K*b*c*M := by linarith only [e,sq_nonneg (d*l-c*M)]
    _ = _ := by rw [← ek,← et]; ring

theorem pole_budget {l c b k t M K T a H W p Q : ℝ}
    (hl : 0 < l) (hl' : l < 1) (hm : 0 < M) (hh : 0 < H)
    (el : l = c+b) (ek : k*(c*l) = K) (et : t*l = b)
    (em : M = l^2-2*K) (ew : W = H+a) (eq : Q*H = W^2)
    (ht : T^2 ≤ M*(1-p-Q)) (hs : Q < 2*k*t) :
    T + 2*a < l - l*p/2 - (l-t)*k := by
  have ha : 4*a ≤ Q := by
    apply le_of_mul_le_mul_right _ hh
    rw [ew] at eq
    linarith only [eq,sq_nonneg (H-a)]
  have hu : 2*l*T ≤ M + l^2*(1-p-Q) := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg l),sq_nonneg (M-l*T)]
  have hv : 2*T ≤ 2*l-2*k*c-l*(p+Q) := by
    apply le_of_mul_le_mul_left _ hl
    rw [em,← ek] at hu
    linarith only [hu]
  linarith only [hv,ha,mul_lt_mul_of_pos_left hs (sub_pos.mpr hl'),
    congrArg (fun z : ℝ => k*z) el,congrArg (fun z : ℝ => k*z) et]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
