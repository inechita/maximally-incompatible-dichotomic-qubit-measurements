import QubitMeasurements.Seven.Ten471Cover

/-!
# Strict polygon bound for (12,471)

Use the secant below the central length and the tangent above its
complement. The two split-pair certificates then give a strict estimate
on every closed rectangle. No choice between quadratic roots is needed.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

set_option maxHeartbeats 1800000

noncomputable section

theorem chord_bound {b r s : ℝ} (h0 : 0 ≤ b) (hb : b ≤ s) (hr : s ≤ r) :
    chord b r s ≤ cubic s := by
  have hq : 0 ≤ s+b+r := by linarith
  apply sub_nonneg.mp
  rw [show cubic s - chord b r s = 4*(s-b)*(r-s)*(s+b+r) by unfold cubic chord; ring]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb))
    (sub_nonneg.mpr hr)) hq

theorem tangent_bound {h s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ 1/2)
    (hu : 0 ≤ h) (hv : h ≤ 1/2) : majorant s ≤ tangent h s := by
  have hc : 0 ≤ 9/2 - 2*(s^2 + 2*s*h + 3*h^2) := by
    linarith only [pow_le_pow_left₀ h0 hs 2, pow_le_pow_left₀ hu hv 2,
      mul_le_mul hs hv hu (by norm_num : (0 : ℝ) ≤ 1/2)]
  apply sub_nonneg.mp
  rw [show tangent h s - majorant s =
    (s-h)^2*(9/2-2*(s^2+2*s*h+3*h^2)) by unfold tangent majorant; ring]
  exact mul_nonneg (sq_nonneg _) hc

theorem upper_complement {s K W D : ℝ} (h0 : 0 ≤ s) (hs : s ≤ 1/2)
    (hK : 0 ≤ K) (hw : W = K*cubic s) (hbase : W^2 + D^2 = K^2) :
    D ≤ K*majorant s := by
  have hm : 0 ≤ majorant s := by
    have h := pow_le_pow_left₀ h0 hs 2
    rw [show majorant s = (1-4*s^2)*(1-s^2/2) by unfold majorant; ring]
    exact mul_nonneg (by linarith only [h]) (by linarith only [h])
  rw [hw] at hbase
  have hsq : D^2 = K^2 * (1 - cubic s ^ 2) := by linarith only [hbase]
  apply from_square (mul_nonneg hK hm)
  rw [hsq]
  apply sub_nonneg.mp
  rw [show (K * majorant s)^2 - K^2*(1-cubic s^2) =
    (K * (1-4*s^2) * s^2/2)^2 by unfold cubic majorant; ring]
  exact sq_nonneg _

theorem budget (j : ℝ) {K a : ℝ} (hcircle : K^2 + a^2 = 1) :
    target j K a ≤ 191/100 * radius j := by
  unfold target
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply from_square (radius_pos j).le
  rw [radius_sq]
  simpa only [hcircle,one_mul] using dot_square K a (1-j) j

theorem scalar {K a l W D d e f g : ℝ} (hK : 0 < K) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (_hW : 0 ≤ W) (hD : 0 ≤ D) (hd : 0 ≤ d) (he : 0 ≤ e) (_hf : 0 ≤ f) (_hg : 0 ≤ g)
    (hcircle : K^2 + a^2 = 1) (hs : l/K ≤ 1/2)
    (hw : W = K * (3*(l/K) - 4*(l/K)^3)) (hbase : W^2 + D^2 = K^2)
    (hp : D^2 = d^2 + 2*d*a) (hq : f^2 = D^2 + d^2)
    (hr : a^2 = e^2 + 2*e*W) (ht : g^2 = a^2 + e^2) :
    3*l + f + g < 191/100 := by
  let s := l / K
  have h0 : 0 ≤ s := div_nonneg hl hK.le
  have h1 : s ≤ 1/2 := hs
  have hS : s*K = l := div_mul_cancel₀ _ hK.ne'
  have hw' : W = K*cubic s := hw
  have hi := rectangle s K a (add_pos_of_pos_of_nonneg hK ha) h0 h1
    (by simpa using ha) (by linarith only [hK])
  obtain ⟨b,r,j,hb,hbs,hsr,hr₂,hin⟩ := hi
  have hD' : D ≤ K*tangent ((b+r)/2) s :=
    (upper_complement h0 h1 hK.le hw' hbase).trans
      (mul_le_mul_of_nonneg_left (tangent_bound h0 h1 (by linarith) (by linarith)) hK.le)
  have hW' : K*chord b r s ≤ W := by
    rw [hw']
    exact mul_le_mul_of_nonneg_left (chord_bound hb hbs hsr) hK.le
  unfold Estimates Admits at hin
  obtain ⟨u,v,F,G,hU,hV,hcost⟩ := hin
  have hF := hU.bound hD hd hD' le_rfl hp hq
  have hG := hV.bound ha he le_rfl hW' hr ht
  by_contra! hh
  have hz : (191/100)*radius j ≤ (3*s*K+F+G)*radius j :=
    mul_le_mul_of_nonneg_right (by linarith only [hh,hF,hG,hS]) (radius_pos j).le
  exact (hcost.trans_le (budget j hcircle)).not_ge hz

end

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
