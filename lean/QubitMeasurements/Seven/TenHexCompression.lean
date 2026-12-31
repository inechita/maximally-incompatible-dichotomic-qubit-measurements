import QubitMeasurements.Seven.TenHexLoss

/-! Joint Cauchy bound in cap units. Keep the height deficit in
the sum of squared prices, with the smaller of the two loss rates. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Compression

noncomputable section
set_option maxHeartbeats 2400000

variable {a K g L : ℝ}

def mass (a g : ℝ) : ℝ := a + rise a g

theorem mass_pos (ha : 0 ≤ a) (hg : 0 < g) : 0 < mass a g :=
  add_pos_of_nonneg_of_pos ha (rise_pos a hg)

theorem mass_sq (a g : ℝ) : mass a g ^ 2 = a^2 + g^2 := by
  unfold mass
  linarith only [rise_eq a g]

theorem mass_mono {d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (he : d ≤ g) :
    mass a d ≤ mass a g := by
  apply le_of_sq_le_sq _ (mass_pos ha (hd.trans_le he)).le
  rw [mass_sq,mass_sq]
  exact add_le_add le_rfl (pow_le_pow_left₀ hd.le he 2)

theorem common_rate {r d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (he : d ≤ g)
    (hr : r ≤ 1) (hc : r * mass a d ≤ rise a d) :
    r * mass a g ≤ rise a g := by
  have h := mul_le_mul_of_nonneg_left (mass_mono ha hd he) (sub_nonneg.mpr hr)
  unfold mass at *
  linarith only [h,hc]

theorem regular_cost (p : Pair a K g) (ha : 0 ≤ a)
    (h : p.gain ≤ rise a g * p.q) (r : ℝ) (hr : r * mass a g ≤ rise a g) :
    p.cost^2 ≤ mass a g * ((2-r) * rise a g + r*p.q) := by
  have e := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (p.height_cap ha))
  unfold Pair.gain at h
  unfold mass at e ⊢
  linarith only [e,h,rise_eq a g]

/-- Use a guaranteed pair length to strengthen the lower endpoint of g.
To certify d ≤ g it suffices that the maximal regular price at d is at
most the given length floor. -/
theorem regular_floor (p : Pair a K g) (ha : 0 ≤ a)
    (h : p.gain ≤ rise a g * p.q) {d ℓ : ℝ} (hd : 0 < d)
    (hℓ : 0 ≤ ℓ) (hz : ℓ ≤ p.cost) (hc : 2 * mass a d * rise a d ≤ ℓ^2) :
    d ≤ g := by
  have ht := regular_cost p ha h 0 (by simpa using (rise_pos a p.gpos).le)
  have hp : 2 * mass a d * rise a d ≤ 2 * mass a g * rise a g := by
    linarith only [ht,hc,pow_le_pow_left₀ hℓ hz 2]
  by_contra! hg
  have hm := mass_mono ha p.gpos hg.le
  have hm' : mass a g < mass a d := by
    refine lt_of_le_of_ne hm ?_
    intro he
    have hs := mass_sq a g
    rw [he,mass_sq] at hs
    linarith only [hs,pow_lt_pow_left₀ hg p.gpos.le (by decide : (2 : ℕ) ≠ 0)]
  have he : rise a g < rise a d := by
    unfold mass at hm'
    linarith only [hm']
  linarith only [hp,mul_lt_mul_of_pos_left he (mass_pos ha p.gpos),
    mul_le_mul_of_nonneg_right hm (rise_pos a hd).le]

theorem weighted_sq {p q x y u v : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : x^2 ≤ p*u) (hy : y^2 ≤ q*v) : (x+y)^2 ≤ (p+q)*(u+v) := by
  apply le_of_mul_le_mul_left _ (mul_pos hp hq)
  linarith only [mul_le_mul_of_nonneg_left hx (mul_pos hq (add_pos hp hq)).le,
    mul_le_mul_of_nonneg_left hy (mul_pos hp (add_pos hp hq)).le,
    sq_nonneg (q*x-p*y)]

def charge (a P r B : ℝ) : ℝ := P*((2-r)*(P-2*a)+r*B)

theorem compress (s : Flow L) (h : s.left.gain ≤ rise s.a s.g*s.left.q)
    (r : ℝ) (hl : r * mass s.a s.g ≤ rise s.a s.g)
    (hr : r * mass s.a s.h ≤ rise s.a s.h) :
    (s.left.cost+s.right.cost)^2 ≤
      charge s.a (mass s.a s.g + mass s.a s.h) r (s.left.q+s.right.q) := by
  have hu := regular_cost s.left s.apos.le h r hl
  have hv := regular_cost s.right s.apos.le (s.right.regular s.apos.le s.regular).le r hr
  have ht := weighted_sq (mass_pos s.apos.le s.left.gpos)
    (mass_pos s.apos.le s.right.gpos) hu hv
  unfold charge
  unfold mass at ht ⊢
  linarith only [ht]

theorem charge_mono {P U r B C : ℝ} (ha : 0 ≤ a) (hp : 2*a ≤ P)
    (hU : P ≤ U) (hr : 0 ≤ r) (hr' : r ≤ 2) (hb : 0 ≤ B) (hc : B ≤ C) :
    charge a P r B ≤ charge a U r C := by
  have h1 := sub_nonneg.mpr hr'
  have h2 := sub_nonneg.mpr hp
  have ht : 0 ≤ U := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha).trans (hp.trans hU)
  exact mul_le_mul hU (add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_sub hU (le_refl (2*a))) h1) (mul_le_mul_of_nonneg_left hc hr))
      (add_nonneg (mul_nonneg h1 h2) (mul_nonneg hr hb)) ht

/-- Certificate test for one bin of the smaller outer merged length. -/
theorem strict (s : Flow L) (h : s.left.gain ≤ rise s.a s.g*s.left.q)
    {r d U B T : ℝ} (hd : 0 < d) (hg : d ≤ s.g) (hh : d ≤ s.h)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : r * mass s.a d ≤ rise s.a d)
    (hu : mass s.a s.g + mass s.a s.h ≤ U) (hb : s.left.q+s.right.q ≤ B)
    (ht : 0 < T-s.a-s.marked.cost)
    (hs : charge s.a U r B < (T-s.a-s.marked.cost)^2) : L < T := by
  have hw := compress s h r (common_rate s.apos.le hd hg hr' hc)
    (common_rate s.apos.le hd hh hr' hc)
  have hp : 2*s.a ≤ mass s.a s.g + mass s.a s.h := by
    unfold mass
    linarith only [rise_pos s.a s.left.gpos,rise_pos s.a s.right.gpos]
  have he := charge_mono s.apos.le hp hu hr (by linarith only [hr'])
    (add_pos s.left.qpos s.right.qpos).le hb
  have hh' := lt_of_pow_lt_pow_left₀ 2 ht.le ((hw.trans he).trans_lt hs)
  linarith only [s.score,hh']

end

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Compression
