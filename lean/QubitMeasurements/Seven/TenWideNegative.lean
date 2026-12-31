import QubitMeasurements.Seven.TenWRayRoute
import QubitMeasurements.Seven.TenWConeBand
import QubitMeasurements.Seven.TenWConeGuard

/-! Only wide frames with strictly negative cone polynomial still need
a price test. In particular the zero boundary has already been paid. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
local notation "Vec₃" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3000000

def WideNegative : Prop :=
  ∀ x h τ σ y, View x h τ σ → Bounds x h τ σ y →
    let f := frame x h τ σ
    f.b*(f.q+f.r) < 50*(f.p+f.s)*f.a →
    Slice f y → start f < y → y < finish f h →
    conePoly f y < 0 → RayTest f y

theorem wide_strict (hc : WideNegative) {d : Site} {v : Fin 7 → Vec₃}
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
  have htest : RayTest f y := by
    rcases le_or_gt 0 (conePoly f y) with hn|hn
    · exact cone_sound k hn
    exact hc x h τ σ y hv hb hw k hl hu hn
  have he := pull hk k htest
  unfold f at he
  rw [hr,ha,hd',hp,hq,ht,hs] at he
  exact he

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
