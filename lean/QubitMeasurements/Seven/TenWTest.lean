import QubitMeasurements.Seven.TenWDomain

/-! Eliminate both real choices in the planar certificate.
The four prices are zero, the stationary tangent, the capped tangent
and the radial price. Only the stationary tangent needs side tests.
All price denominators are cleared in the statement of PlanarTest. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3200000
noncomputable section

section Arithmetic
variable {F T C j L U q z w : ℝ}

/-- The sign is essential before squaring. -/
def Pass (F T C : ℝ) : Prop := 0 < C-F-T ∧ 4*F*T ≤ (C-F-T)^2

theorem pass_iff (hf : 0 ≤ F) (ht : 0 < T) :
    Pass F T C ↔ ∃ j : ℝ, 0 < j ∧ (1+j)*(j*F+T) ≤ j*C := by
  constructor
  · rintro ⟨hx,hd⟩
    let j := 2*T/(C-F-T)
    have hj : 0 < j := div_pos (by positivity) hx
    have he : j*(C-F-T) = 2*T := div_mul_cancel₀ _ hx.ne'
    have hq : F*j^2 ≤ T := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
      rw [mul_assoc F,← mul_pow,he]
      linarith only [mul_le_mul_of_nonneg_left hd ht.le]
    exact ⟨j,hj,by linarith only [he,hq]⟩
  · rintro ⟨j,hj,he⟩
    have hq : F*j^2+T ≤ j*(C-F-T) := by linarith only [he]
    refine ⟨pos_of_mul_pos_right ((add_pos_of_nonneg_of_pos
      (mul_nonneg hf (sq_nonneg j)) ht).trans_le hq) hj.le,?_⟩
    linarith only [mul_le_mul_of_nonneg_left hq hf,sq_nonneg (C-F-T-2*F*j)]

/-- Maximize the concave tangent on its whole closed interval. -/
theorem tangent_cases (hl : 0 < L) (hz : 0 ≤ z)
    (hc : z*q ≤ L) (he : (w+z^2/2)*L ≤ z*U) :
    w ≤ 0 ∨ (0 ≤ U ∧ U*q ≤ L^2 ∧ w*(2*L^2) ≤ U^2) ∨
    w*(2*q^2) ≤ 2*U*q-L^2 := by
  rcases le_total U 0 with hu|hu
  · left
    apply le_of_mul_le_mul_right _ hl
    linarith only [he,mul_nonpos_of_nonneg_of_nonpos hz hu,
      mul_nonneg (sq_nonneg z) hl.le]
  right
  rcases le_total (U*q) (L^2) with hh|hh
  · exact Or.inl ⟨hu,hh,by
      linarith only [mul_le_mul_of_nonneg_right he hl.le,sq_nonneg (U-z*L)]⟩
  right
  apply le_of_mul_le_mul_right _ hl
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg q),
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hh),
    mul_nonneg (sq_nonneg (L-z*q)) hl.le]

theorem tangent_stationary (hl : 0 < L) (hu : 0 ≤ U)
    (hc : U*q ≤ L^2) (he : w*(2*L^2) = U^2) :
    ∃ z : ℝ, 0 ≤ z ∧ z*q ≤ L ∧ (w+z^2/2)*L ≤ z*U := by
  let z := U/L
  have hz : z*L = U := div_mul_cancel₀ _ hl.ne'
  refine ⟨z,div_nonneg hu hl.le,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hl
    linarith only [congrArg (fun x : ℝ => x*q) hz,hc]
  · apply le_of_mul_le_mul_right _ hl
    rw [← hz] at he ⊢
    linarith only [he]

theorem tangent_capped (hl : 0 < L) (hq : 0 < q)
    (he : w*(2*q^2) = 2*U*q-L^2) :
    ∃ z : ℝ, 0 ≤ z ∧ z*q ≤ L ∧ (w+z^2/2)*L ≤ z*U := by
  let z := L/q
  have hz : z*q = L := div_mul_cancel₀ _ hq.ne'
  refine ⟨z,(div_pos hl hq).le,hz.le,?_⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq)
  rw [← hz] at he ⊢
  linarith only [congrArg (fun x : ℝ => x*(z*q)) he]

end Arithmetic

def radialTop (a b p q r s : ℝ) :=
  b^2*base p q r s^2-2*a*offset b p s*base p q r s-offset b p s^2

def radialBase (ρ p q r s : ℝ) :=
  (4*base p q r s + 2*ρ*(p+s))*base p q r s

def Offer (ρ a b p q r s W V : ℝ) : Prop :=
  (W = 0 ∧ V = 1) ∨
  (0 ≤ signed b p q r s ∧ signed b p q r s*q ≤ base p q r s^2 ∧
    W = signed b p q r s^2 ∧ V = 2*base p q r s^2) ∨
  (W = 2*signed b p q r s*q-base p q r s^2 ∧ V = 2*q^2) ∨
  (W = radialTop a b p q r s ∧ V = radialBase ρ p q r s)

/-- Evaluate one price as numerator W and positive denominator V. -/
def Signs (ρ a b M N D W V : ℝ) : Prop :=
  Pass ((ρ*(ρ+a)*(293/125*ρ^2-29/99*(a-b)^2)*V-3/2*b^2*W)*D)
    (ρ*(ρ+a)*(M*(M+N))*V)
    (365/100*(ρ*(ρ+a))*(ρ^2*D+M^2)*V)

/-- No divisions, roots or existential choices. -/
def PlanarTest (ρ a b p q r s : ℝ) : Prop :=
  let S := Signs ρ a b (denominator a b p q r s) (numerator a b p q r s)
    (triple a b p q r s)
  S 0 1 ∨
  (0 ≤ signed b p q r s ∧ signed b p q r s*q ≤ base p q r s^2 ∧
    S (signed b p q r s^2) (2*base p q r s^2)) ∨
  S (2*signed b p q r s*q-base p q r s^2) (2*q^2) ∨
  S (radialTop a b p q r s) (radialBase ρ p q r s)

section Prices
variable {ρ a b M N D p q r s w W V : ℝ}

theorem signs_iff (hv : 0 < V) (hd : 0 < D)
    (hf : 0 ≤ budget ρ a b w) (ht : 0 < ρ*(ρ+a)*(M*(M+N))) (hw : w*V = W) :
    Signs ρ a b M N D W V ↔ ∃ j, 0 < j ∧ sufficesAt ρ a b M N D w j := by
  have he : (ρ*(ρ+a)*(293/125*ρ^2-29/99*(a-b)^2)*V-3/2*b^2*W)*D =
      budget ρ a b w*D*V := by rw [← hw,budget]; ring
  rw [Signs,he,pass_iff (mul_nonneg (mul_nonneg hf hd.le) hv.le) (mul_pos ht hv)]
  constructor
  · rintro ⟨j,hj,h⟩
    refine ⟨j,hj,?_⟩
    unfold sufficesAt
    apply le_of_mul_le_mul_right _ hv
    linarith only [h]
  · rintro ⟨j,hj,h⟩
    unfold sufficesAt at h
    exact ⟨j,hj,by linarith only [mul_le_mul_of_nonneg_right h hv.le]⟩

theorem offer_iff :
    PlanarTest ρ a b p q r s ↔ ∃ W V, Offer ρ a b p q r s W V ∧
      Signs ρ a b (denominator a b p q r s) (numerator a b p q r s)
        (triple a b p q r s) W V := by
  constructor
  · rintro (h|⟨h₁,h₂,h⟩|h|h)
    · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,h⟩
    · exact ⟨_,_,Or.inr (Or.inl ⟨h₁,h₂,rfl,rfl⟩),h⟩
    · exact ⟨_,_,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),h⟩
    · exact ⟨_,_,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)),h⟩
  · rintro ⟨W,V,h,k⟩
    rcases h with ⟨rfl,rfl⟩|⟨h₁,h₂,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl k
    · exact Or.inr (Or.inl ⟨h₁,h₂,k⟩)
    · exact Or.inr (Or.inr (Or.inl k))
    · exact Or.inr (Or.inr (Or.inr k))

theorem Region.base_pos (h : Region ρ a b p q r s) : 0 < base p q r s :=
  add_pos (mul_pos (add_pos h.qp h.rp) h.sp) (mul_pos h.qp h.pp)

theorem Region.radial_pos (h : Region ρ a b p q r s) : 0 < radialBase ρ p q r s := by
  have hr : 0 < ρ := by linarith only [h.radius]
  exact mul_pos (add_pos (mul_pos (by norm_num) h.base_pos)
    (mul_pos (by positivity) (add_pos h.pp h.sp))) h.base_pos

theorem Region.candidate (h : Region ρ a b p q r s) (k : Offer ρ a b p q r s W V) :
    0 < V ∧ Paid ρ a b p q r s (W/V) := by
  rcases k with ⟨rfl,rfl⟩|⟨h₁,h₂,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨zero_lt_one,Or.inl ⟨0,le_rfl,by simpa using h.base_pos.le,by norm_num⟩⟩
  · have hv : 0 < 2*base p q r s^2 := mul_pos (by norm_num) (sq_pos_of_pos h.base_pos)
    exact ⟨hv,Or.inl (tangent_stationary h.base_pos h₁ h₂ (div_mul_cancel₀ _ hv.ne'))⟩
  · have hv : 0 < 2*q^2 := mul_pos (by norm_num) (sq_pos_of_pos h.qp)
    exact ⟨hv,Or.inl (tangent_capped h.base_pos h.qp (div_mul_cancel₀ _ hv.ne'))⟩
  · refine ⟨h.radial_pos,Or.inr ?_⟩
    rw [mul_assoc]
    exact (div_mul_cancel₀ (radialTop a b p q r s) h.radial_pos.ne').le

theorem Region.dominate (h : Region ρ a b p q r s) (k : Paid ρ a b p q r s w) :
    ∃ W V, Offer ρ a b p q r s W V ∧ w*V ≤ W := by
  rcases k with ⟨z,hz,hc,he⟩ | hr
  · rcases tangent_cases h.base_pos hz hc he with hu|⟨hu,hv,hw⟩|hu
    · exact ⟨0,1,Or.inl ⟨rfl,rfl⟩,by simpa using hu⟩
    · exact ⟨_,_,Or.inr (Or.inl ⟨hu,hv,rfl,rfl⟩),hw⟩
    · exact ⟨_,_,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),hu⟩
  · rw [mul_assoc] at hr
    exact ⟨_,_,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)),hr⟩

theorem Region.price_bound (h : Region ρ a b p q r s) (k : Paid ρ a b p q r s w) :
    w ≤ b^2/2 := by
  have hr : 0 < ρ := by linarith only [h.radius]
  have ha : 0 < a := by linarith only [h.ap,hr]
  have hb : 0 < b := by linarith only [h.bp,hr]
  rcases k with ⟨z,hz,_,he⟩ | he
  · have hu : signed b p q r s ≤ b*base p q r s := by
      unfold signed base
      linarith only [mul_pos hb (mul_pos h.qp h.pp)]
    apply le_of_mul_le_mul_right _ h.base_pos
    linarith only [he,mul_le_mul_of_nonneg_left hu hz,
      mul_nonneg (sq_nonneg (z-b)) h.base_pos.le]
  · have hz : 0 < offset b p s := mul_pos (mul_pos (mul_pos (by norm_num) hb) h.pp) h.sp
    apply le_of_mul_le_mul_right _ h.radial_pos
    unfold radialBase
    linarith only [he,mul_pos (mul_pos ha hz) h.base_pos,sq_nonneg (offset b p s),
      sq_nonneg (b*base p q r s),
      mul_pos (sq_pos_of_pos hb) (mul_pos hr (mul_pos (add_pos h.pp h.sp) h.base_pos))]

theorem Region.budget_pos (h : Region ρ a b p q r s) (k : Paid ρ a b p q r s w) :
    0 < budget ρ a b w := by
  have hr : 0 < ρ := by linarith only [h.radius]
  have ha : 0 < a := by linarith only [h.ap,hr]
  have hb : 0 < b := by linarith only [h.bp,hr]
  have hb' : b^2 ≤ ρ^2 := by linarith only [h.radial,sq_nonneg a]
  have hg : 2*ρ^2 ≤ 293/125*ρ^2-29/99*(a-b)^2 := by
    linarith only [h.radial,mul_pos ha hb,sq_nonneg ρ]
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left hg (mul_pos hr (add_pos hr ha)).le,
    mul_le_mul_of_nonneg_left (h.price_bound k) (sq_nonneg b),
    pow_le_pow_left₀ (sq_nonneg b) hb' 2,mul_pos (pow_pos hr 3) ha,pow_pos hr 4]

theorem Region.triple_pos (h : Region ρ a b p q r s) :
    0 < triple a b p q r s ∧
    0 < ρ*(ρ+a)*(denominator a b p q r s*(denominator a b p q r s+numerator a b p q r s)) := by
  have hr : 0 < ρ := by linarith only [h.radius]
  have ha : 0 < a := by linarith only [h.ap,hr]
  have hb : 0 < b := by linarith only [h.bp,hr]
  have ht : 0 < tv a b p q r s := add_pos
    (mul_pos (add_pos (add_pos ha h.qp) h.rp) h.rp)
    (mul_pos (add_pos (add_pos hb h.pp) h.sp) h.pp)
  have hm : 0 < denominator a b p q r s :=
    add_pos (mul_pos h.xy h.yz) (mul_pos (add_pos h.xy h.yz) ht)
  have hn : 0 < numerator a b p q r s := by linarith only [h.share,hm]
  exact ⟨mul_pos (mul_pos h.xy h.yz) ht,mul_pos (mul_pos hr (add_pos hr ha))
    (mul_pos hm (add_pos hm hn))⟩

theorem improve_price {w' j : ℝ} (hd : 0 < D) (hj : 0 < j)
    (hw : w ≤ w') (h : sufficesAt ρ a b M N D w j) : sufficesAt ρ a b M N D w' j := by
  have he : budget ρ a b w' ≤ budget ρ a b w := by
    unfold budget
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg b)]
  unfold sufficesAt at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left he
    (mul_pos (mul_pos (add_pos zero_lt_one hj) hj) hd).le]

theorem Region.test_iff (h : Region ρ a b p q r s) :
    PlanarTest ρ a b p q r s ↔ Certificate ρ a b p q r s := by
  rw [offer_iff]
  obtain ⟨hd,ht⟩ := h.triple_pos
  constructor
  · rintro ⟨W,V,k,hp⟩
    obtain ⟨hv,hw⟩ := h.candidate k
    obtain ⟨j,hj,he⟩ := (signs_iff hv hd (h.budget_pos hw).le ht (div_mul_cancel₀ W hv.ne')).mp hp
    exact ⟨W/V,j,hw,hj,he⟩
  · rintro ⟨w,j,k,hj,hp⟩
    obtain ⟨W,V,hc,hle⟩ := h.dominate k
    obtain ⟨hv,hw⟩ := h.candidate hc
    refine ⟨W,V,hc,(signs_iff hv hd (h.budget_pos hw).le ht (div_mul_cancel₀ W hv.ne')).mpr ?_⟩
    exact ⟨j,hj,improve_price hd hj ((le_div_iff₀ hv).mpr hle) hp⟩
end Prices

theorem signed_reduction
    (hc : ∀ ρ a b p q r s, Region ρ a b p q r s → PlanarTest ρ a b p q r s)
    {d : Site} {x : Fin 7 → V₃} (hd : d = site1794 ∨ d = site2170) (h : Model d x) :
    normSum x < benchmark :=
  planar_reduction (fun _ _ _ _ _ _ _ hs => hs.test_iff.mp (hc _ _ _ _ _ _ _ hs)) hd h

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
