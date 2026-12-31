import QubitMeasurements.Seven.TenFourSums
import QubitMeasurements.Seven.TenFourPrice

/-! Two affine interpolations remove the interval search. The middle
interval is used only if its endpoints are ordered. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Four

theorem inside {f : ℝ → ℝ} {a b x : ℝ} (hl : a ≤ x) (hr : x ≤ b)
    (ha : 0 < f a) (hb : 0 < f b)
    (h : (b-a)*f x = (b-x)*f a + (x-a)*f b) : 0 < f x := by
  rcases hl.eq_or_lt with e|e
  · exact e ▸ ha
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (hl.trans hr))
  rw [h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr) ha.le)
    (mul_pos (sub_pos.mpr e) hb)

theorem compare {L T H m p r x C E : ℝ}
    (hm : 0 < m) (hp : 0 < p) (ht : 0 < T) (he : 0 ≤ E)
    (hr : r = m + 3*p) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hl : L < 2) (hb : r ≤ 7/5)
    (hc : 16/r ≤ C) (hc' : 1/m+3/p ≤ C)
    (ha : (1-x)*C ≤ H) (ha' : (1-x)*C*m^2+r*x-T ≤ H*m^2)
    (hd : r*m^2+r-T-(m^3+3*p^3+(m+2*p)*E) ≤ H*m^2)
    (pa : 0 < 20*r-16*T-4*L*r^2)
    (pb : 0 < r-T+(3*p-4*L)*m^2-3*p^3+4*(1-p^2)*m^2/T-(m+2*p)*E) :
    4*L < H+4*x/T := by
  have hr' : 0 < r := by rw [hr]; positivity
  let b := T/r
  let t := 1-p^2
  let f := fun y : ℝ => (1-y)*(16/r)+4*y/T-4*L
  have h₀ : 0 < f 0 := by
    have hh : 8 < 16/r := by rw [lt_div_iff₀ hr']; linarith only [hb]
    unfold f
    simp only [sub_zero,one_mul,mul_zero,zero_div,add_zero]
    linarith only [hh,hl]
  have hb' : 0 < f b := by
    have eq : f b = (20*r-16*T-4*L*r^2)/r^2 := by
      unfold b f; field_simp; ring
    rw [eq]
    exact div_pos pa (sq_pos_of_pos hr')
  rcases le_total x b with h|h
  · have h' := inside hx h h₀ hb' (by unfold f; ring)
    unfold f at h'
    linarith only [h',ha,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu)]
  have price : 0 < r*m^2+r-T-(m^3+3*p^3+(m+2*p)*E)+(4*t/T-4*L)*m^2 := by
    unfold t; rw [hr] at pb ⊢
    simp only [div_eq_mul_inv] at pb ⊢
    linarith only [pb]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg m)
  rcases le_total t x with htx|hxt
  · linarith only [price,hd,mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htx (show (0:ℝ) ≤ 4 by norm_num))
        ht.le) (sq_nonneg m)]
  let g := fun y : ℝ => (1-y)*C*m^2+r*y-T+(4*y/T-4*L)*m^2
  have hleft : 0 < g b := by
    have hk : r*b = T := by unfold b; field_simp
    have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (sub_nonneg.mpr (h.trans hu))) (sq_nonneg m)
    have ho := mul_pos hb' (sq_pos_of_pos hm)
    unfold f at ho
    unfold g
    linarith only [ho,hn,hk]
  have hright : 0 < g t := by
    have heq : (1-t)*(1/m+3/p)*m^2+r*t = r*m^2+r-(m^3+3*p^3) := by
      rw [hr]; unfold t; field_simp; ring
    have hnt : 0 ≤ 1-t := by unfold t; nlinarith [sq_nonneg p]
    unfold g
    linarith only [heq,price,mul_nonneg (show 0 ≤ m+2*p by positivity) he,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' hnt) (sq_nonneg m)]
  have h' := inside h hxt hleft hright (by unfold g; ring)
  unfold g at h'
  linarith only [h',ha']

theorem four_gain {L T : ℝ} (l z : Fin 4 → ℝ) (hl : ∀ i, 0 < l i)
    (hz : ∀ i, l i^2 ≤ 1-z i) (hz' : ∀ i, 0 ≤ z i)
    (ht : ∑ i, l i * z i ≤ T) (hL : 9553/5000 ≤ L)
    (hf : 2 * L^2 / 3 + (L - ∑ i, l i)^2 / 3 + (∑ i, l i^2) + 3*(T-L/3)^2 ≤ 3) :
    0 < T ∧ ∃ j, 4*L < (∑ i, (1-z i)/l i)+4*z j/T := by
  obtain ⟨m,p,e,hp,hpm,he,hmax,hr,hq,hi,hb⟩ := three l hl
  rw [hr,hq] at hf
  have hm := hp.trans_le hpm
  set r := m+3*p
  have hh : 2*L^2/3 + (L-r)^2/3 + r^2/4 + 3*(T-L/3)^2 ≤ 3 := by
    unfold r at *
    linarith only [hf,he,sq_nonneg (m-p)]
  have hT : 0 < T := by
    by_contra! h
    nlinarith only [hL,h,hh,sq_nonneg (L-r),sq_nonneg r]
  have hhi : L < 2 := by
    nlinarith only [hh,sq_nonneg (T-L/3),sq_nonneg (7*r-4*L)]
  have hr' : r ≤ 7/5 := by
    linarith only [hh,sq_nonneg (T-L/3),sq_nonneg (L-9553/5000),
      sq_nonneg (L-r-(9553/5000-7/5)),sq_nonneg (r-7/5),hL]
  obtain ⟨pa,pb⟩ := prices hL hm hp hpm hT he (by
    unfold r at hf
    linarith only [hf])
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  obtain ⟨ha,ha',hd⟩ := payments hl hmax hz (fun i => hj i (Finset.mem_univ _)) ht
  rw [hr] at ha' hd
  refine ⟨hT,j,compare hm hp hT he rfl (hz' j) ?_ hhi hr'
    (harmonic hl (by positivity) hr) hi ha ha' ?_ pa pb⟩
  · linarith only [hz j,sq_nonneg (l j)]
  · linarith only [hd,hb]

end QubitSettings.Seven.Census.Deletion.Ten.Four
