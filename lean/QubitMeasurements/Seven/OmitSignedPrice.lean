import QubitMeasurements.Seven.OmitRegion

/-! The lower estimate uses strict positivity of the actual linear factor. The unsigned quadratic equation alone would leave a second sheet. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {r k p v a b u : ℝ} {g : Gram}

theorem signed_product {M X Y P L D S : ℝ}
    (hm : 0 < M) (hl : 0 < L) (hr : L^2 = D*S) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hd : M*X ≤ D) (hs : M*Y ≤ S) (hp : L ≤ M*P) :
    0 < P ∧ X*Y ≤ P^2 := by
  have h := (mul_le_mul hd hs (mul_nonneg hm.le hy)
    ((mul_nonneg hm.le hx).trans hd)).trans (hr.symm.le.trans (pow_le_pow_left₀ hl.le hp 2))
  refine ⟨pos_of_mul_pos_right (hl.trans_le hp) hm.le,?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  linarith only [h]

theorem Rates.price_bound (h : Rates r k p v a b) (s : Region g r k) (t : Sheet g u) :
    p+(g.a-r)-(g.b+g.c-2*r)/4 <
      u+g.E+v*(2*g.d+g.B)+a*g.A := by
  have hm := s.small
  unfold Gram.trace at hm
  obtain ⟨ha,hb⟩ := s.penalties
  have hx : r-30*k^2 ≤ g.a-g.A := by linarith only [s.x,ha]
  have hy : 1-153/1000+r-2*k-60*k^2 ≤ 1-g.b-g.c-(2*g.d+g.B) := by
    linarith only [s.x,hb,hm]
  obtain ⟨hd,hs,hp⟩ := s.estimates h.scale u
  obtain ⟨hu,hsq⟩ := signed_product t.area t.signed t.root
    (h.radius.le.trans hx) (h.body.le.trans hy) hd hs hp
  have hl : b ≤ u+g.E := (sq_le_sq₀ h.price.le hu.le).mp (h.low.trans
    ((mul_le_mul hx hy h.body.le (h.radius.le.trans hx)).trans hsq))
  have hv : 0 ≤ 2*g.d+g.B :=
    add_nonneg (mul_nonneg (by norm_num) s.d) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hA : 0 ≤ g.A := mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hxy := recover hsq hl h.first hv
    (show g.a-g.A ≤ 2*v*b by linarith only [hm,s.y,s.z,hA,h.dv])
  rw [mul_comm (g.a-g.A)] at hxy
  have hv' := mul_nonneg h.first hv
  have hxy' := recover hxy (hl.trans (le_add_of_nonneg_right hv')) h.second hA
    (show 1-g.b-g.c ≤ 2*a*b by linarith only [s.y,s.z,h.da])
  have hf := h.affine (sub_nonneg.mpr s.x)
    (show 0 ≤ g.b+g.c-2*r by linarith only [s.y,s.z]) (by linarith only [hm])
  have hr : 0 < u+g.E+v*(2*g.d+g.B)+a*g.A :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hu hv') (mul_nonneg h.second hA)
  by_contra! he
  linarith only [hf,hxy',pow_le_pow_left₀ hr.le he 2]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
