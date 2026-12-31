import QubitMeasurements.Seven.SixData601

/-!
# Six contacts force a sharp bound on the merged length

The two marked columns and the sum of the four spare columns lie in
the plane normal to the flip. Use a Gram determinant instead of
coordinates in that plane. This also covers a vanishing spare sum.
-/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

noncomputable section

def rest (z : Fin 7 → V3) := z 3 + z 4 + z 5 + z 6

theorem sum_marks (z : Fin 7 → V3) (a b e : ℤˣ) :
    (∑ i, marks a b e i • z i) = a • z 0 + b • z 1 + rest z + e • z 2 := by
  simp [marks, Fin.sum_univ_succ, rest]
  abel

structure Planar (u v c d : V3) : Prop where
  ud : inner ℝ u d = 0
  vd : inner ℝ v d = 0
  cd : inner ℝ c d = 0
  uc : inner ℝ u c = -inner ℝ u v
  vc : inner ℝ v c = -inner ℝ u v
  obtuse : inner ℝ u v ≤ 0
  radius : ‖u - v‖ ^ 2 + ‖c‖ ^ 2 = 1 - ‖d‖ ^ 2

theorem both_sides (y d : V3) (h : ∀ e : ℤˣ, ‖y + e • d‖ ^ 2 = 1) :
    inner ℝ y d = 0 ∧ ‖y‖ ^ 2 + ‖d‖ ^ 2 = 1 := by
  have hp := h 1
  have hn := h (-1)
  simp only [Units.smul_def, Units.val_neg, Units.val_one, one_smul, neg_smul,
    ← sub_eq_add_neg, norm_add_sq_real, norm_sub_sq_real] at hp hn
  constructor <;> linarith

theorem planar_aux (u v c d : V3)
    (ht : ∀ a b e : ℤˣ, a = 1 ∨ b = 1 → ‖a • u + b • v + c + e • d‖ ^ 2 = 1)
    (hc : ‖-u + -v + c + d‖ ^ 2 ≤ 1) : Planar u v c d := by
  have ht' (a b : ℤˣ) (ha : a = 1 ∨ b = 1) :=
    both_sides (a • u + b • v + c) d (fun e => ht a b e ha)
  obtain ⟨h1,e1⟩ := ht' 1 1 (Or.inl rfl)
  obtain ⟨h2,e2⟩ := ht' 1 (-1) (Or.inl rfl)
  obtain ⟨h3,e3⟩ := ht' (-1) 1 (Or.inr rfl)
  simp only [Units.smul_def, Units.val_neg, Units.val_one, one_smul, neg_smul,
    norm_add_sq_real, norm_neg, inner_add_left, inner_neg_left, inner_neg_right]
    at h1 h2 h3 e1 e2 e3 hc
  constructor <;> first | linarith | (rw [norm_sub_sq_real]; linarith)

theorem planar {z : Fin 7 → V3} (hc : maxSignedSum z ≤ 1) (ht : Six z) :
    Planar (z 0) (z 1) (rest z) (z 2) := by
  apply planar_aux
  · intro a b e h
    rw [← sum_marks]
    exact ht a b e h
  · have he := maxSignedSum_le_iff.mp hc (marks (-1) (-1) 1)
    rw [sum_marks] at he
    simp only [Units.smul_def, Units.val_neg, Units.val_one, one_smul, neg_smul] at he
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (by norm_num)

variable {u v c d : V3}

theorem Planar.det (h : Planar u v c d) (hd : 0 < ‖d‖) :
    (1 - ‖d‖ ^ 2) * ((‖u‖ * ‖v‖) ^ 2 - inner ℝ u v ^ 2) =
      (‖u‖ * ‖v‖) ^ 2 * ‖u - v‖ ^ 2 := by
  have he := cross_minor_zero ![d,u,v,c] ![d,u,v,c]
  rw [Minor.expand] at he
  simp [Minor.two, ← real_inner_comm d u, ← real_inner_comm d v, ← real_inner_comm d c,
    ← real_inner_comm c u, ← real_inner_comm c v, ← real_inner_comm v u, h.ud, h.vd, h.cd,
    h.uc, h.vc] at he
  rw [← h.radius, norm_sub_sq_real]
  apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
  linarith only [he]

theorem pair_square {a b t H S : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ≤ 0)
    (hs : S = a ^ 2 - 2 * t + b ^ 2)
    (he : H * ((a * b) ^ 2 - t ^ 2) = (a * b) ^ 2 * S) :
    4 * H * ((a + b) ^ 2 - S) ≤ (a + b) ^ 4 := by
  have hp := mul_pos ha hb
  have hq : 0 < a * b - t := by linarith
  have hw : 0 ≤ (a - b) ^ 2 * ((a * b - t) * (a - b) ^ 2 - 8 * (a * b) * t) := by
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by positivity) ht).trans (by positivity)))
  subst S
  apply le_of_mul_le_mul_left _ hq
  linarith only [he,hw]

theorem Planar.loss (h : Planar u v c d) (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (hd : 0 < ‖d‖) :
    4 * (1 - ‖d‖ ^ 2) * ((‖u‖ + ‖v‖) ^ 2 - ‖u - v‖ ^ 2) ≤ (‖u‖ + ‖v‖) ^ 4 :=
  pair_square hu hv h.obtuse (by rw [norm_sub_sq_real]) (h.det hd)

end

end QubitSettings.Seven.Census.Thirteen.SixContacts
