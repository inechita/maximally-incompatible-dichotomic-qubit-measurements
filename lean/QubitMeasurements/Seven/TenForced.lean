import QubitMeasurements.Seven.TenSupport0
import QubitMeasurements.Seven.TenSupport1
import QubitMeasurements.Seven.TenSupport2
import QubitMeasurements.Seven.TenSupport3
import QubitMeasurements.Seven.TenSupport4
import QubitMeasurements.Seven.TenRegular

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope

noncomputable section
set_option maxHeartbeats 3000000

open Thirteen.A4
theorem domain {x : ℝ} (hl : 77/1000 ≤ x) (hh : x ≤ 535/1000) : Support x := by
  rcases le_total x (140/1000) with h|h
  · exact region0 hl h
  rcases le_total x (250/1000) with i|i
  · exact region1 h i
  rcases le_total x (350/1000) with j|j
  · exact region2 i j
  rcases le_total x (450/1000) with k|k
  · exact region3 j k
  exact region4 k hh

variable {L : ℝ} {f : Frame L}
/-- A competitive score forces the regular gain bound on each merged pair,
including those with strictly positive transverse offset. -/
structure Regular (e : Frame L) : Prop where
  left : e.left.gain ≤ rise e.a e.g*e.left.q
  marked : e.marked.gain ≤ rise e.a e.z*e.marked.q
  right : e.right.gain ≤ rise e.a e.h*e.right.q

theorem forced (w : Window f) (hl : benchmark ≤ L) : Regular f := by
  have hk := f.Kpos
  have ha := f.apos
  obtain ⟨ha',ha''⟩ := w.axis
  have hk' : 22/25 < f.K := by nlinarith [f.circle]
  have hu : f.K ≤ 1 := by nlinarith [f.circle,sq_nonneg f.a]
  let x := f.a/f.K
  let i := f.g/f.K
  let j := f.z/f.K
  let k := f.h/f.K
  have hx : f.a=f.K*x := (mul_div_cancel₀ _ hk.ne').symm
  have hi : f.g=f.K*i := (mul_div_cancel₀ _ hk.ne').symm
  have hj : f.z=f.K*j := (mul_div_cancel₀ _ hk.ne').symm
  have hh : f.h=f.K*k := (mul_div_cancel₀ _ hk.ne').symm
  have dom : Support x := by
    apply domain
    · exact (le_div_iff₀ hk).mpr (by linarith)
    · exact (div_le_iff₀ hk).mpr (by linarith)
  obtain ⟨n,m,b,hc,hb,hbase,hfits⟩ := dom
  obtain ⟨gi,zj,hk₁⟩ := w.floors hl
  obtain ⟨⟨_,gi'⟩,⟨_,zj'⟩,⟨_,hk₂⟩⟩ := w.angles
  have il : 1/4 ≤ i := (le_div_iff₀ hk).mpr (by linarith)
  have jl : 1/4 ≤ j := (le_div_iff₀ hk).mpr (by linarith)
  have kl : 1/4 ≤ k := (le_div_iff₀ hk).mpr (by linarith)
  have hp : i^2+j^2+k^2+2*i*j*k=1 := by
    have he := f.plane
    rw [hi,hj,hh] at he
    apply mul_left_cancel₀ (pow_ne_zero 3 hk.ne')
    linarith only [he]
  have hz := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hk.le (show 0 ≤ b by linarith)) (bend_sum il jl kl hp)
  have hcost : f.K*(519/1000+2*base n m x)+f.a < L := by
    apply lt_of_le_of_lt _ (benchmark_lower.trans_le hl)
    have ht : f.K*n+f.a*m ≤ 47767/25000 := by
      apply le_of_sq_le_sq _ (by norm_num)
      have hm := congrArg (fun t => t*(n^2+m^2)) f.circle
      linarith only [hm,hc,sq_nonneg (f.a*n-f.K*m)]
    unfold base
    linarith only [ht,hx,congrArg (fun y => y*m) hx]
  obtain ⟨cg,cz,ch⟩ := w.charge
  have bg := w.left.2.2.2
  have bz := w.marked.2.2.2
  have bh := w.right.2.2.2
  have hg := either_cap f.left ha.le hk' hb hx hi cg bg hbase
    (hfits i il ((div_le_iff₀ hk).mpr (by linarith)))
  have hz' := either_cap f.marked ha.le hk' hb hx hj cz bz hbase
    (hfits j jl ((div_le_iff₀ hk).mpr (by linarith)))
  have hr := either_cap f.right ha.le hk' hb hx hh ch bh hbase
    (hfits k kl ((div_le_iff₀ hk).mpr (by linarith)))
  refine ⟨le_of_not_gt fun he => ?_,le_of_not_gt fun he => ?_,le_of_not_gt fun he => ?_⟩
  · linarith only [f.score,hcost,hz,hz',hr,adjusted_cap f.left ha.le hk' hb hi cg bg he]
  · linarith only [f.score,hcost,hz,hg,hr,adjusted_cap f.marked ha.le hk' hb hj cz bz he]
  · linarith only [f.score,hcost,hz,hg,hz',adjusted_cap f.right ha.le hk' hb hh ch bh he]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope
