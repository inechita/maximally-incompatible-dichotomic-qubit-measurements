import QubitMeasurements.Seven.TenHexSegment

/-!
# Bounding the two outer masses by their endpoint prices

At the lower product endpoint, the same positive parameter pays for both
cross terms. At the upper endpoint the two squares coincide. Both tests
retain equality, including the case of a single product value.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint

open Compression

set_option maxHeartbeats 900000

variable {L a T t w W r V U : ℝ}

theorem low_price (hb : 0 ≤ base T t w) (hW : a^2 + base T t w ≤ W)
    (hr : 0 < r) (hlo : W+r+w^2/r+(1+W/r)*a^2 ≤ U^2) :
    Endpoint a T t U w := by
  have hm : r*W + r^2 + w^2 + (r+W)*a^2 ≤ r*U^2 := by
    calc
      _ = r*(W+r+w^2/r+(1+W/r)*a^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hr.le
  have hp : r^2 + (a^4 + a^2*base T t w + w^2) ≤ r*slack a T t U w := by
    unfold slack
    linarith only [hm,mul_le_mul_of_nonneg_left hW (add_nonneg hr.le (sq_nonneg a))]
  constructor
  · have hz : 0 ≤ r^2 + (a^4 + a^2*base T t w + w^2) := by positivity
    exact nonneg_of_mul_nonneg_right (hz.trans hp) hr
  · unfold quad
    linarith only [hp,sq_nonneg (slack a T t U w - 2*r)]

theorem high_price (hw : 0 ≤ w) (he : base T t w = 2*w)
    (hhi : 4*a^2 + 4*w ≤ U^2) : Endpoint a T t U w := by
  have hp : 2*a^2 + 2*w ≤ slack a T t U w := by
    unfold slack
    linarith only [hhi,he]
  have hn : 0 ≤ 2*a^2 + 2*w := by positivity
  refine ⟨hn.trans hp,?_⟩
  unfold quad
  rw [he]
  linarith only [pow_le_pow_left₀ hn hp 2]

theorem two_ends (e : Frame L) (ht : e.K*t = e.z)
    (hw : Compression.cut (e.K^2-e.z^2) t (5/19) w ≤ 0)
    (hg : 5/19 ≤ e.g) (hh : 5/19 ≤ e.h)
    (hW : 1-e.z^2-2*t*w ≤ W) (hr : 0 < r)
    (hlo : W+r+w^2/r+(1+W/r)*e.a^2 ≤ V)
    (hhi : 4*e.a^2 + 2*e.K*(e.K-e.z) ≤ V) :
    (Compression.mass e.a e.g + Compression.mass e.a e.h)^2 ≤ V := by
  have hl := low_of_floor e ht (by norm_num : (0:ℝ) ≤ 5/19) hg hh hw
  have hu := universal_high e
  have hn := (mul_pos e.left.gpos e.right.gpos).le.trans hu
  have hv : 0 ≤ V := by linarith only [hhi,hn,sq_nonneg e.a]
  have ht' : 0 ≤ t := nonneg_of_mul_nonneg_right (e.marked.gpos.le.trans_eq ht.symm) e.Kpos
  have hb : 0 ≤ base (e.K^2-e.z^2) t w := by
    have hx := frame_base e ht
    unfold base at hx ⊢
    linarith only [hx, sq_nonneg e.g, sq_nonneg e.h, mul_nonneg ht' (sub_nonneg.mpr hl)]
  have hb' : e.a^2 + base (e.K^2-e.z^2) t w ≤ W := by
    unfold base
    linarith only [e.circle,hW]
  have he : base (e.K^2-e.z^2) t (e.K*(e.K-e.z)/2) = 2*(e.K*(e.K-e.z)/2) := by
    unfold base
    linear_combination (e.z-e.K)*ht
  have p := low_price (U := Real.sqrt V) hb hb' hr (by rwa [Real.sq_sqrt hv])
  have q := high_price (a := e.a) (U := Real.sqrt V) hn he
    (by rw [Real.sq_sqrt hv]; linarith only [hhi])
  have hm := envelope e ht (Real.sqrt_nonneg V) hl hu p q
  have hs := add_pos (mass_pos e.apos.le e.left.gpos) (mass_pos e.apos.le e.right.gpos)
  exact (pow_le_pow_left₀ hs.le hm 2).trans_eq (Real.sq_sqrt hv)

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
