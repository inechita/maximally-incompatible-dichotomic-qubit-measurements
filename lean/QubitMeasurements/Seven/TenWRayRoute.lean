import QubitMeasurements.Seven.TenWNarrow
import QubitMeasurements.Seven.TenWSlopes
import QubitMeasurements.Seven.TenWRayOrder

/-! A common strict-score reduction. Physical angles in the narrow
sector need no panels. Elsewhere the linear-price and discriminant
tests can be freely mixed on the same ray. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
local notation "Vec₃" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3000000

inductive Route (f : Frame) : ℝ → ℝ → Prop
  | slope {l u : ℝ} : Slopes f l u → Route f l u
  | void {l u : ℝ} : 0 ≤ l → Exit f l u → Route f l u
  | panel {l u : ℝ} : Cover f l u → Route f l u
  | join {l m u : ℝ} : Route f l m → Route f m u → Route f l u

theorem Route.sound {f : Frame} {l u y : ℝ} (h : Route f l u)
    (hr : f.R^2 = f.a^2+f.b^2) (g : Slice f y) :
    l ≤ y → y ≤ u → RayTest f y := by
  induction h with
  | slope hs => exact hs.sound hr g
  | void hl he => exact fun hy hu => (he.sound g hl hy hu).elim
  | panel hp => exact hp.sound hr g
  | @join a b c _ _ ih ik =>
    intro hl hu
    rcases le_total y b with hy|hy
    · exact ih hl hy
    · exact ik hy hu

def WideRoutes : Prop :=
  ∀ x h τ σ, View x h τ σ →
    let f := frame x h τ σ
    f.b*(f.q+f.r) < 50*(f.p+f.s)*f.a →
    0 < B f (start f) → start f < finish f h → Route f (start f) (finish f h)

theorem routes_strict (hc : WideRoutes) {d : Site} {v : Fin 7 → Vec₃}
    (hd : d = site1794 ∨ d = site2170) (hm : Model d v) :
    normSum v < benchmark := by
  refine signed_reduction ?_ hd hm
  intro ρ a b p q r s g
  rcases le_or_gt (50*(p+s)*a) (b*(q+r)) with hn|hn
  · exact g.test_iff.mpr (g.narrow hn)
  obtain ⟨K,x,h,τ,σ,y,hk,hb,hr,ha,hd',hp,hq,ht,hs⟩ := coordinates g
  let f := frame x h τ σ
  have hg : Dilation f K y := by
    unfold Dilation f
    rw [hr,ha,hd',hp,hq,ht,hs]
    exact g
  have hy : 0 < y := by linarith only [hb.yl]
  have k := slice hk hy hg
  have hv : View x h τ σ :=
    ⟨hb.xl,hb.xu,hb.hp,hb.hu,hb.tl,hb.tu,hb.sl,hb.su,hb.right,k.ap,k.bp,k.tilt⟩
  have hw : f.b*(f.q+f.r) < 50*(f.p+f.s)*f.a := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ K^2*y by positivity)
    unfold f
    rw [← ha,← hd',← hp,← hq,← ht,← hs] at hn
    linarith only [hn]
  have hl := k.start_lt hb.yl
  have hu := k.finish_gt (lt_min hb.yu ((lt_div_iff₀ hb.hp).mpr hb.py))
  have hh := k.before (le_trans (by norm_num : (0:ℝ) ≤ 1/18) (le_max_left _ _)) hl
  have htest := (hc x h τ σ hv hw hh (hl.trans hu)).sound
    (circle_frame x h τ σ) k hl.le hu.le
  have he := pull hk k htest
  unfold f at he
  rw [hr,ha,hd',hp,hq,ht,hs] at he
  exact he

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
