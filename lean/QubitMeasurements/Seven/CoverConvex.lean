import QubitMeasurements.Seven.CoverPrice

/-! Joint convexity of the three edge bounds and concavity of the circular height. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def mix (t u v : ℝ) := (1-t)*u + t*v

variable {t : ℝ}

theorem mix_mono (ht : 0 ≤ t) (ht' : t ≤ 1) {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
    mix t a c ≤ mix t b d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left hc ht)

theorem mix_same (t x : ℝ) : mix t x x = x := by unfold mix; ring

theorem hyp_mix (ht : 0 ≤ t) (ht' : t ≤ 1) (x y u v : ℝ) :
    hyp (mix t x u) (mix t y v) ≤ mix t (hyp x y) (hyp u v) := by
  have he : x*u+y*v ≤ hyp x y * hyp u v := by
    have hs : (x*u+y*v)^2 ≤ (hyp x y * hyp u v)^2 := by
      rw [mul_pow,hyp_sq,hyp_sq]
      linarith only [sq_nonneg (x*v-y*u)]
    nlinarith only [hs,mul_nonneg (hyp_pos x y) (hyp_pos u v)]
  have hn : 0 ≤ mix t (hyp x y) (hyp u v) := by
    simpa only [mix_same] using mix_mono ht ht' (hyp_pos x y) (hyp_pos u v)
  have hs : hyp (mix t x u) (mix t y v) ^ 2 ≤ mix t (hyp x y) (hyp u v) ^ 2 := by
    rw [hyp_sq]
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg ht (sub_nonneg.mpr ht')),
      congrArg (fun w => (1-t)^2*w) (hyp_sq x y),congrArg (fun w => t^2*w) (hyp_sq u v)]
  nlinarith only [hs,hn]

theorem co_mix (ht : 0 ≤ t) (ht' : t ≤ 1) {d e : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) : mix t (co d) (co e) ≤ co (mix t d e) := by
  have h (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : hyp (co u) u = 1 := by
    unfold hyp
    rw [co_circle h0 h1,Real.sqrt_one]
  have hh := hyp_mix ht ht' (co d) d (co e) e
  rw [h d hd hd',h e he he',mix_same] at hh
  apply Real.le_sqrt_of_sq_le
  linarith only [hyp_sq (mix t (co d) (co e)) (mix t d e),
    pow_le_pow_left₀ (hyp_pos _ _) hh 2]

theorem edge_mix (ht : 0 ≤ t) (ht' : t ≤ 1) {w u z : ℝ} (hw : mix t w u ≤ z)
    (x v : ℝ) : edge z (mix t x v) ≤ mix t (edge w x) (edge u v) := by
  have h : gap z (mix t x v) ≤ mix t (gap w x) (gap u v) := by
    have h0 := hyp_mix ht ht' w x u v
    have hm : gap z (mix t x v) ≤ gap (mix t w u) (mix t x v) := by
      have aux (r a : ℝ) : hyp z a ≤ hyp r a + (z-r) ∨ z < r := by
        rcases lt_or_ge z r with h|h
        · exact Or.inr h
        left
        have h1 := gap_nonneg r a
        unfold gap at h1
        nlinarith only [h,hyp_sq z a,hyp_sq r a,hyp_pos r a,mul_nonneg (sub_nonneg.mpr h) h1]
      unfold gap
      linarith only [(aux _ (mix t x v)).resolve_right (not_lt.mpr hw)]
    apply hm.trans
    unfold gap mix
    unfold mix at h0
    linarith only [h0]
  apply le_trans _ (hyp_mix ht ht' x (gap w x) v (gap u v))
  unfold edge
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ (gap_nonneg _ _) h 2))

theorem high_mix (ht : 0 ≤ t) (ht' : t ≤ 1) {d e : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (a b : ℝ) :
    high (mix t a b) (mix t d e) ≤ mix t (high a d) (high b e) := by
  unfold high
  exact max_le ((edge_mix ht ht' le_rfl d e).trans
    (mix_mono ht ht' (le_max_left _ _) (le_max_left _ _)))
    ((edge_mix ht ht' (co_mix ht ht' hd hd' he he') d e).trans
      (mix_mono ht ht' (le_max_right _ _) (le_max_right _ _)))

end

end QubitSettings.Seven.Census.Thirteen.Doubled
