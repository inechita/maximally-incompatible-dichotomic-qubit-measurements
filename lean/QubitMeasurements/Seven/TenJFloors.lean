import QubitMeasurements.Seven.TenJMoment

/-!
# Explicit outer floors and moment cuts

The numerical constants below are rational witnesses for tangent
planes on entire closed axis bands. The marked corner uses the
remaining variance of both unmerged pairs.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint

noncomputable section
set_option maxHeartbeats 2500000
local notation "T₀" => (47767/25000 : ℝ)
variable {a A b d : ℝ}

/-- A linear rejection test for boxes near the upper axis corner. -/
theorem Moment.support (hm : Moment a A b) : 7629*a-4771*A+6604*b < 4818 := by
  unfold Moment momentValue at hm
  linarith only [hm,sq_nonneg (a-797/2000),sq_nonneg (A-301/2000),
    sq_nonneg (b-189/500),sq_nonneg (a+A+b-927/1000)]

theorem Moment.corner (hm : Moment a A b) (ha : 797/2000 ≤ a)
    (hA : A ≤ 301/2000) (hb : 189/500 ≤ b) : False := by
  linarith only [hm.support,ha,hA,hb]

theorem Floor.support (c r y : ℝ) (hd : 0 ≤ d) (hc : 0 < c) (hr : 0 < r)
    (hg : d^2 ≤ r^2+2*a*r) (ht : d^2+r^2 ≤ c^2)
    (hy : 3*c+y ≤ T₀) (hs : 3 ≤ outerCost y c+(5*y+c-T₀)*(a-y)/2) :
    Floor a A b d :=
  ⟨hd,.inr ⟨c,r,hc,hr,hg,ht,.inl ⟨y,hy,hs⟩⟩⟩

/-- A single floor, independent of the marked data, for all axes. -/
theorem floor273 (ha : 77/1000 ≤ a) : Floor a A b (273/1000) := by
  rcases le_total a (201/1000) with h|h
  · refine Floor.support (3425/10000) (2067/10000) (201/1000)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) ?_
    · linarith only [ha]
    · unfold outerCost
      linarith only [h]
  rcases le_total a (261/1000) with i|i
  · refine Floor.support (306/1000) (1381/10000) (261/1000)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) ?_
    · linarith only [h]
    · unfold outerCost
      linarith only [i]
  rcases le_total a (290/1000) with j|j
  · refine Floor.support (2969/10000) (1167/10000) (290/1000)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) ?_
    · linarith only [i]
    · unfold outerCost
      linarith only [j]
  rcases le_total a (312/1000) with k|k
  · refine Floor.support (2937/10000) (1083/10000) (312/1000)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) ?_
    · linarith only [j]
    · unfold outerCost
      linarith only [k]
  refine Floor.support (2917/10000) (1026/10000) (80949/250000)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) ?_
  · linarith only [k]
  · norm_num [outerCost]

theorem floor281 (ha : 360/1000 ≤ a) : Floor a A b (281/1000) := by
  refine Floor.support (298/1000) (97/1000) (360/1000)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) ?_
  · linarith only [ha]
  · unfold outerCost
    linarith only [ha]

theorem floor288 (ha : 380/1000 ≤ a) : Floor a A b (288/1000) := by
  refine Floor.support (305/1000) (97/1000) (380/1000)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) ?_
  · linarith only [ha]
  · unfold outerCost
    linarith only [ha]

theorem floor294 (ha : 390/1000 ≤ a) : Floor a A b (294/1000) := by
  refine Floor.support (311/1000) (99/1000) (390/1000)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) ?_
  · linarith only [ha]
  · unfold outerCost
    linarith only [ha]

theorem floor297 (ha : 395/1000 ≤ a) : Floor a A b (297/1000) := by
  refine Floor.support (314/1000) (100/1000) (395/1000)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) ?_
  · linarith only [ha]
  · unfold outerCost
    linarith only [ha]

/-- On this marked region the cost of either outer pair exceeds
366/1000. Keep both lower and upper boundary values in the test. -/
theorem floor340 (ha : 360/1000 ≤ a) (hu : a ≤ 47/100) (hA : A ≤ 18/100)
    (hb : 36/100 ≤ b) (hv : b ≤ 47/100) : Floor a A b (340/1000) := by
  refine ⟨by norm_num,.inr ⟨366/1000,1354/10000,by norm_num,by norm_num,
    ?_,by norm_num,.inr ⟨?_,?_⟩⟩⟩
  · linarith only [ha]
  · linarith only [hu,hA,hv]
  · unfold momentValue
    linarith only [ha,hA,hb,sq_nonneg (a-36/100),sq_nonneg (A-18/100),
      sq_nonneg (b-36/100),sq_nonneg (a+A+b-90/100)]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
