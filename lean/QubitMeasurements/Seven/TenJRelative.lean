import QubitMeasurements.Seven.TenJFloors

/-! A simultaneous lower bound for both exterior lengths in units of K.
The common tangent at the top of each band avoids selecting one exterior
orientation. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
noncomputable section
set_option maxHeartbeats 3500000
variable {L a K A b l h c r : ℝ}

theorem relative_band (ha : l ≤ a) (hb : a ≤ h)
    (hk : 0 < K) (hc : K^2+a^2 = 1)
    (hz : 0 ≤ l) (hp : 0 < c) (hr : 0 < r)
    (he : (287/1000)^2 * (1-l^2) ≤ r^2+2*l*r)
    (ht : (287/1000)^2 * (1-l^2)+r^2 ≤ c^2)
    (hy : 3*c+h ≤ 47767/25000)
    (hs : 5*h+c ≤ 47767/25000)
    (ho : 3 ≤ outerCost h c) : Floor a A b (287/1000*K) := by
  have hm : (287/1000*K)^2 ≤ (287/1000)^2*(1-l^2) := by
    linarith only [hc,pow_le_pow_left₀ hz ha 2]
  refine Floor.support c r h (by positivity) hp hr ?_ ?_ hy ?_
  · linarith only [hm,he,mul_le_mul_of_nonneg_right ha hr.le]
  · linarith only [hm,ht]
  · linarith only [ho,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hb)]

theorem relative_floor (ha : 77/1000 ≤ a) (hk : 0 < K) (hc : K^2+a^2 = 1) :
    Floor a A b (287/1000*K) := by
  rcases le_total a (181/1000) with b0|a0
  · refine relative_band (c := 36054/100000) (r := 21933/100000)
      ha b0 hk hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [outerCost]
  rcases le_total a (230/1000) with b1|a1
  · refine relative_band (c := 32169/100000) (r := 15431/100000)
      a0 b1 hk hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [outerCost]
  rcases le_total a (255/1000) with b2|a2
  · refine relative_band (c := 30885/100000) (r := 13182/100000)
      a1 b2 hk hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [outerCost]
  rcases le_total a (269/1000) with b3|a3
  · refine relative_band (c := 30310/100000) (r := 12188/100000)
      a2 b3 hk hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [outerCost]
  rcases le_total a (278/1000) with b4|a4
  · refine relative_band (c := 30005/100000) (r := 11671/100000)
      a3 b4 hk hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [outerCost]
  rcases le_total a (285/1000) with b5|a5
  · refine relative_band (c := 29815/100000) (r := 11352/100000)
      a4 b5 hk hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [outerCost]
  rcases le_total a (291/1000) with b6|a6
  · refine relative_band (c := 29670/100000) (r := 11112/100000)
      a5 b6 hk hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [outerCost]
  rcases le_total a (298/1000) with b7|a7
  · refine relative_band (c := 29547/100000) (r := 10910/100000)
      a6 b7 hk hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [outerCost]
  rcases le_total a (308/1000) with b8|a8
  · refine relative_band (c := 29405/100000) (r := 10680/100000)
      a7 b8 hk hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [outerCost]
  have hm : (287/1000*K)^2 ≤ (287/1000)^2*(1-(308/1000)^2) := by
    linarith only [hc,pow_le_pow_left₀ (by norm_num) a8 2]
  refine Floor.support (29205/100000) (10361/100000) (323726/1000000)
    (by positivity) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_
  · linarith only [hm,a8]
  · linarith only [hm]
  · norm_num [outerCost]

theorem relative_outer (e : Flow L) (h : Window e.toFrame) (hl : benchmark ≤ L) :
    287/1000*e.K < e.g ∧ 287/1000*e.K < e.h :=
  Floor.outer e h hl (relative_floor h.axis.1.le e.Kpos e.circle)

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
