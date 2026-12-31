import QubitMeasurements.Seven.RectangleCofactor

/-! Two admissible roots must lie strictly on opposite sides of the turning condition. Equality gives a single admissible root. No separation estimate is needed. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {q : Quartic} {u v : ℝ}

theorem Admissible.der_nonpos (hu : Admissible q u) (hd : 0 ≤ q.D u) :
    q.dP u ≤ 0 := by
  apply le_of_mul_le_mul_left _ hu.den
  rw [hu.sign,mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hd) hu.tilt.le

theorem Admissible.der_nonneg (hu : Admissible q u) (hd : q.D u ≤ 0) :
    0 ≤ q.dP u := by
  apply le_of_mul_le_mul_left _ hu.den
  rw [hu.sign,mul_zero]
  exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hd) hu.tilt.le

theorem Admissible.right_turn (hu : Admissible q u) (hv : Admissible q v) (h : u < v) :
    0 < q.D v := by
  by_contra! hd
  have hl : v+q.factorLin u v < 0 := by
    unfold Quartic.factorLin
    linarith only [h,hv.small hd,hv.beta]
  have hf : q.factor u v v < 0 := by
    unfold Quartic.factor
    linarith only [hu.factor_neg hv h.ne,mul_neg_of_pos_of_neg hv.pos hl]
  have he := (Quartic.at_roots hu.root hv.root h.ne).2
  exact (hv.der_nonneg hd).not_gt (by rw [he]; exact mul_neg_of_pos_of_neg (sub_pos.mpr h) hf)

theorem Admissible.opposite (hu : Admissible q u) (hv : Admissible q v) (h : u < v) :
    q.D u < 0 ∧ 0 < q.D v := by
  obtain ⟨he,hf⟩ := Quartic.at_roots hu.root hv.root h.ne
  have hr := hu.right_turn hv h
  refine ⟨?_,hr⟩
  by_contra! hd
  have ha : 0 ≤ q.factor u v u := by
    by_contra! hn
    exact (hu.der_nonpos hd).not_gt (by rw [he]; exact mul_pos_of_neg_of_neg (sub_neg.mpr h) hn)
  have ht : 0 < u+q.factorLin u v := by
    apply pos_of_mul_pos_right _ hu.pos.le
    unfold Quartic.factor at ha
    linarith only [ha,hu.factor_neg hv h.ne]
  have hb : 0 < q.factor u v v := by
    unfold Quartic.factor at ha ⊢
    linarith only [ha,mul_pos (sub_pos.mpr h) (add_pos hv.pos ht)]
  exact (hv.der_nonpos hr.le).not_gt (by rw [hf]; exact mul_pos (sub_pos.mpr h) hb)

theorem Admissible.left_unique (hu : Admissible q u) (hv : Admissible q v)
    (hl : q.D u ≤ 0) (hr : q.D v ≤ 0) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · exact (hr.not_gt (hu.right_turn hv h)).elim
  · exact h
  · exact (hl.not_gt (hv.right_turn hu h)).elim

theorem Admissible.right_unique (hu : Admissible q u) (hv : Admissible q v)
    (hl : 0 ≤ q.D u) (hr : 0 ≤ q.D v) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · exact (hl.not_gt (hu.opposite hv h).1).elim
  · exact h
  · exact (hr.not_gt (hv.opposite hu h).1).elim

theorem Admissible.double_unique (hu : Admissible q u) (hv : Admissible q v)
    (hc : q.dP u = 0) : u = v := by
  have h := hu.common.mp hc
  rcases le_total (q.D v) 0 with hl | hr
  · exact hu.left_unique hv h.le hl
  · exact hu.right_unique hv h.ge hr

theorem Admissible.no_third (hu : Admissible q u) (hv : Admissible q v) (hne : u ≠ v)
    {p : ℝ} (hp : Admissible q p) : p = u ∨ p = v := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨a,b⟩ := hu.opposite hv h
    exact (le_total (q.D p) 0).imp (hp.left_unique hu · a.le) (hp.right_unique hv · b.le)
  · obtain ⟨a,b⟩ := hv.opposite hu h
    exact (le_total 0 (q.D p)).imp (hp.right_unique hu · b.le) (hp.left_unique hv · a.le)

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
