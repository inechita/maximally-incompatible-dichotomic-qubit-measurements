import QubitMeasurements.Seven.TenOuterSix
import QubitMeasurements.Seven.TenJRelative
import QubitMeasurements.Seven.TenHexSegment

/-! Transfer the six closed regions to the two outer lengths.
The two endpoints can coincide. The proof does not divide by their difference. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.Outer
noncomputable section
open Compression
set_option maxHeartbeats 5000000
variable {t x y K z a U L : ℝ}

theorem endpoint (ht : K*t = z) (hx : a^2 = x*K^2)
    (hu : U^2 = 4*a^2 + 2*K*(K-z) + (6/25)*a^2*t)
    (ht0 : 0 ≤ t) (hx0 : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 ≤ det t y x x) :
    Endpoint a (K^2-z^2) t U (y*K^2) := by
  have ee : slack a (K^2-z^2) t U (y*K^2) = K^2 * gap t y x := by
    unfold slack base gap
    rw [hu, ← ht, hx]
    ring
  refine ⟨?_,?_⟩
  · rw [ee]
    unfold gap
    positivity
  · unfold quad
    rw [ee, show a^4 = (a^2)^2 by ring, hx, ← ht]
    unfold base
    unfold det at hh
    linear_combination K^4*hh

theorem balanced (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : 0 ≤ x) :
    0 ≤ det t ((1-t)/2) x x := by
  have hm := sub_nonneg.mpr ht'
  have he : det t ((1-t)/2) x x =
      6/25*t*x*(6/25*t*x+4*x+2*(1-t)) := by
    unfold det gap
    ring
  rw [he]
  positivity

theorem native (f : Frame L) (ht : f.K*t = f.z) (hx : f.a^2 = x*f.K^2)
    (hg : D*f.K ≤ f.g) (hh : D*f.K ≤ f.h)
    (hx0 : 0 ≤ x) (hx' : x ≤ 189225/1000000) :
    (Compression.mass f.a f.g + Compression.mass f.a f.h)^2 ≤
      4*f.a^2 + 2*f.K*(f.K-f.z) + (6/25)*f.a^2*t := by
  have hk := f.Kpos
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_right (f.marked.gpos.le.trans_eq ht.symm) hk
  have hp : 0 ≤ D*f.K := by unfold D; positivity
  have hg' := mul_le_mul hg hh hp f.left.gpos.le
  have ht' : t ≤ 836/1000 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
    have hu := hg'.trans (universal_high f)
    rw [← ht] at hu
    unfold D at hu
    linarith only [hu,sq_nonneg f.K]
  have ht1 : t ≤ 1 := by linarith only [ht']
  have hz : 0 ≤ f.K-f.z := by
    rw [← ht]
    linarith only [mul_le_mul_of_nonneg_left ht1 hk.le]
  obtain ⟨u,hu,hc,he⟩ := coverage ht0 ht' hx0 hx'
  have hlo : u*f.K^2 ≤ f.g*f.h := by
    apply low_of_floor f ht hp hg hh
    unfold cut base
    rw [← ht]
    unfold F at hc
    linear_combination f.K^4*hc
  have hhi : f.g*f.h ≤ (1-t)/2*f.K^2 := by
    refine (universal_high f).trans_eq ?_
    rw [← ht]
    ring
  let B := 4*f.a^2 + 2*f.K*(f.K-f.z) + (6/25)*f.a^2*t
  have hb : 0 ≤ B := by unfold B; positivity
  have hs := Real.sq_sqrt hb
  have ho := envelope f ht (Real.sqrt_nonneg B) hlo hhi
    (endpoint ht hx hs ht0 hx0 hu he)
    (endpoint ht hx hs ht0 hx0 (div_nonneg (sub_nonneg.mpr ht1) (by norm_num)) (balanced ht0 ht1 hx0))
  exact (pow_le_pow_left₀ (add_pos (mass_pos f.apos.le f.left.gpos)
    (mass_pos f.apos.le f.right.gpos)).le ho 2).trans_eq hs

theorem square_bound (e : Flow L) (h : Window e.toFrame) (hl : benchmark ≤ L) :
    (Compression.mass e.a e.g + Compression.mass e.a e.h)^2 ≤
      4*e.a^2+2*e.K*(e.K-e.z)+(6/25)*e.a^2*(e.z/e.K) := by
  obtain ⟨hg,hh⟩ := relative_outer e h hl
  have ht : e.K*(e.z/e.K) = e.z := mul_div_cancel₀ _ e.Kpos.ne'
  have hx : e.a^2 = (e.a/e.K)^2*e.K^2 := by
    rw [← mul_pow, div_mul_cancel₀ _ e.Kpos.ne']
  have hi := (div_lt_iff₀ e.Kpos).mpr (domain e h hl).high
  exact native e.toFrame ht hx hg.le hh.le (sq_nonneg _)
    ((pow_le_pow_left₀ (div_pos e.apos e.Kpos).le hi.le 2).trans_eq (by norm_num))

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.Outer
