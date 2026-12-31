import QubitMeasurements.Seven.TenJCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint

noncomputable section
open Compression
set_option maxHeartbeats 3400000

/-- A complete closed axis interval at a marked triple. All prices,
product endpoints and root signs are checked in the native coordinates. -/
def Faces (l h k k' w W r p : ℝ) : Prop :=
  0 < k ∧ 0 < k' ∧ 0 < w ∧ 0 < r ∧ 0 < p ∧ 0 ≤ l ∧
  k^2+h^2 ≤ 1 ∧ 1 ≤ k'^2+l^2 ∧
  w^2 ≤ (5/19)^2*(k^2-4678273/31250000-2*(387/1000/k)*w-(5/19)^2) ∧
  1-4678273/31250000-2*(3869/10000/k')*w ≤ W ∧
  Positive l h (81/200) (73/250) (8249/125000) (217/1000) (4678273/31250000)
    (29/20) p (W+r+w^2/r) (1+W/r)

variable {a K z t : ℝ}

theorem slice {l h k k' w W r p : ℝ}
    (hd : Domain a K z (113/1000) (292/1000) (217/1000))
    (hl : l ≤ a) (hh : a ≤ h) (hc : Faces l h k k' w W r p) :
    Certified a K z (113/1000) (292/1000) (217/1000) := by
  obtain ⟨hk,hk',hw,hr,hp,h₀,hi,hj,hd₁,hd₂,hpos⟩ := hc
  have hz : z^2 = 4678273/31250000 := by linarith only [hd.length]
  have hza : 3869/10000 ≤ z := by nlinarith only [hd.floorZ,hz]
  have hzb : z ≤ 387/1000 := by nlinarith only [hd.floorZ,hz]
  have hK : 0 < K := by linarith only [hd.radius]
  have ha : 0 < a := by linarith only [hd.axis]
  have hu : a < 47/100 := by nlinarith only [hd.high,hd.circle,hK,ha,sq_nonneg a]
  have hk₀ : k ≤ K := by nlinarith only [hk,hi,hd.circle,hK,hh,ha]
  have hk₁ : K ≤ k' := by nlinarith only [hk',hj,hd.circle,hK,hl,h₀]
  have ht : z/K ≤ 387/1000/k :=
    (div_le_div₀ (by norm_num) hzb hk hk₀)
  have ht' : 3869/10000/k' ≤ z/K :=
    div_le_div₀ (by linarith) hza hK hk₁
  refine ⟨z/K,w,W,r,mul_div_cancel₀ _ hK.ne',?_,?_,hr,?_,?_⟩
  · unfold Compression.cut Compression.base
    linarith only [hd₁,hz,mul_le_mul_of_nonneg_right ht hw.le,pow_le_pow_left₀ hk.le hk₀ 2]
  · linarith only [hd₂,hz,mul_le_mul_of_nonneg_right ht' hw.le]
  · rw [hz,show (113:ℝ)/1000+292/1000=81/200 by norm_num,
      show (292:ℝ)/1000=73/250 by norm_num,show (2:ℝ)*(113/1000)*(73/250)=8249/125000 by norm_num]
    exact ⟨l,h,29/20,p,_,_,hl,hh,by norm_num,hp,le_rfl,hpos⟩
  · rw [hz,show (113:ℝ)/1000+292/1000=81/200 by norm_num,
      show (292:ℝ)/1000=73/250 by norm_num,show (2:ℝ)*(113/1000)*(73/250)=8249/125000 by norm_num]
    refine ⟨77/1000,47/100,29/20,6/5,14771727/12031250,109152796/45285625,hd.axis.le,hu.le,by norm_num,by norm_num,?_,balanced_control⟩
    have hka : 441/500 ≤ K := by nlinarith only [hu,ha,hK,hd.circle]
    have hu' : K ≤ 1 := by nlinarith only [hd.circle,sq_nonneg a]
    linarith only [mul_le_mul_of_nonneg_left hza hK.le,hd.circle,
      mul_nonneg (sub_nonneg.mpr hka) (sub_nonneg.mpr hu'),hu',hK]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
