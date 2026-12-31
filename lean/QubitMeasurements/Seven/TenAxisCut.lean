import QubitMeasurements.Seven.TenStrip

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope

noncomputable section
set_option maxHeartbeats 3000000

open Thirteen.A4

theorem axis_bound {L : ℝ} {f : Frame L} (w : Window f) (hl : benchmark ≤ L) :
    f.a < 435/1000*f.K := by
  have hreg := forced w hl
  by_contra! h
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
  have hfits := strip ((le_div_iff₀ hk).mpr h)
    (show x ≤ 535/1000 from (div_le_iff₀ hk).mpr (by linarith))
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
  have hz := mul_nonpos_of_nonneg_of_nonpos hk.le (bend_sum il jl kl hp)
  have ht : f.K*(17508/10000)+f.a*(7651/10000) ≤ 47767/25000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [f.circle,sq_nonneg (f.a*(17508/10000)-f.K*(7651/10000))]
  have hg := (hfits i il ((div_le_iff₀ hk).mpr (by linarith))).cap hk hx hi f.left ha.le hreg.left
  have hm := (hfits j jl ((div_le_iff₀ hk).mpr (by linarith))).cap hk hx hj f.marked ha.le hreg.marked
  have hr := (hfits k kl ((div_le_iff₀ hk).mpr (by linarith))).cap hk hx hh f.right ha.le hreg.right
  unfold base at hg hm hr
  linarith only [hg,hm,hr,f.score,hz,ht,hx,benchmark_lower.trans_le hl]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope
