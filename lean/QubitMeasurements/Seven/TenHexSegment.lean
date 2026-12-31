import QubitMeasurements.Seven.TenHexCompression

/-!
# Two endpoint tests for both outer masses

For t = z/K the sum of the individual squares is affine in w = gh.
Demanding an upper bound U for the sum of their square roots gives a
sign guard and a concave quadratic in w. The predicates below include
both endpoints, including when the two endpoints agree.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Compression

noncomputable section
set_option maxHeartbeats 3200000
variable {a T t U lo hi w d L : ℝ}

def base (T t w : ℝ) : ℝ := T-2*t*w
def slack (a T t U w : ℝ) : ℝ := U^2-(2*a^2+base T t w)
def quad (a T t U w : ℝ) : ℝ :=
  slack a T t U w ^ 2 - 4*(a^4 + a^2*base T t w + w^2)
def Endpoint (a T t U w : ℝ) : Prop :=
  0 ≤ slack a T t U w ∧ 0 ≤ quad a T t U w

theorem between (h0 : 0 ≤ t) (h1 : t^2 ≤ 1) (hl : lo ≤ w) (hh : w ≤ hi)
    (p : Endpoint a T t U lo) (q : Endpoint a T t U hi) : Endpoint a T t U w := by
  rcases lt_or_eq_of_le hl with h|h
  · have hs := h.trans_le hh
    constructor
    · apply p.1.trans
      unfold slack base
      linarith only [mul_nonneg h0 (sub_nonneg.mpr hl)]
    · have he : quad a T t U w * (hi-lo) =
          quad a T t U lo * (hi-w) + quad a T t U hi * (w-lo) +
          4*(1-t^2)*(hi-w)*(w-lo)*(hi-lo) := by
        unfold quad slack base
        ring
      apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hs)
      rw [he]
      have hp := sub_nonneg.mpr hh
      have hq := sub_nonneg.mpr hl
      have ht := sub_nonneg.mpr h1
      have hr := sub_pos.mpr hs
      exact add_nonneg (add_nonneg (mul_nonneg p.2 hp) (mul_nonneg q.2 hq))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) hp) hq) hr.le)
  · exact h ▸ p

theorem frame_base (s : Frame L) (ht : s.K*t = s.z) :
    base (s.K^2-s.z^2) t (s.g*s.h) = s.g^2+s.h^2 := by
  unfold base
  apply mul_left_cancel₀ s.Kpos.ne'
  linear_combination -s.plane - 2*s.g*s.h*ht

theorem envelope (s : Frame L) (ht : s.K*t = s.z) (hu : 0 ≤ U)
    (hl : lo ≤ s.g*s.h) (hh : s.g*s.h ≤ hi)
    (p : Endpoint s.a (s.K^2-s.z^2) t U lo) (q : Endpoint s.a (s.K^2-s.z^2) t U hi) :
    mass s.a s.g + mass s.a s.h ≤ U := by
  have h0 : 0 ≤ t := nonneg_of_mul_nonneg_right (s.marked.gpos.le.trans_eq ht.symm) s.Kpos
  have h1 : t^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos s.Kpos)
    rw [← mul_pow,ht,mul_one]
    exact (sub_pos.mp s.marked.cpos).le
  obtain ⟨hs,hQ⟩ := between h0 h1 hl hh p q
  have hx : 2 * mass s.a s.g * mass s.a s.h ≤ slack s.a (s.K^2-s.z^2) t U (s.g*s.h) := by
    apply le_of_sq_le_sq _ hs
    rw [mul_pow,mul_pow,mass_sq,mass_sq]
    unfold quad at hQ
    unfold slack at hQ ⊢
    rw [frame_base s ht] at hQ ⊢
    linarith only [hQ]
  unfold slack at hx
  rw [frame_base s ht] at hx
  apply le_of_sq_le_sq _ hu
  linarith only [hx,mass_sq s.a s.g,mass_sq s.a s.h]

/-- All products meet this upper endpoint, including g = h. -/
theorem universal_high (s : Frame L) : s.g*s.h ≤ s.K*(s.K-s.z)/2 := by
  apply le_of_mul_le_mul_left _ (add_pos s.Kpos s.marked.gpos)
  linarith only [s.plane,mul_nonneg s.Kpos.le (sq_nonneg (s.g-s.h))]

def cut (T t d w : ℝ) : ℝ := w^2 - d^2 * (base T t w - d^2)

theorem cut_value (s : Frame L) (ht : s.K*t = s.z) (d : ℝ) :
    cut (s.K^2-s.z^2) t d (s.g*s.h) = (s.g^2-d^2)*(s.h^2-d^2) := by
  unfold cut
  rw [frame_base s ht]
  ring

theorem cut_increasing (h0 : 0 ≤ t) (hlo : 0 ≤ lo) (hw : lo < hi) :
    cut T t d lo < cut T t d hi := by
  unfold cut base
  linarith only [pow_lt_pow_left₀ hw hlo (by decide : (2 : ℕ) ≠ 0),
    mul_nonneg (mul_nonneg (sq_nonneg d) h0) (sub_nonneg.mpr hw.le)]

/-- Lower product endpoint from a simultaneous lower bound on both
outer merged lengths. No inverse trigonometry is needed. -/
theorem low_of_floor (s : Frame L) (ht : s.K*t = s.z)
    (hd : 0 ≤ d) (hg : d ≤ s.g) (hh : d ≤ s.h)
    (hc : cut (s.K^2-s.z^2) t d lo ≤ 0) : lo ≤ s.g*s.h := by
  have h0 : 0 ≤ t := nonneg_of_mul_nonneg_right (s.marked.gpos.le.trans_eq ht.symm) s.Kpos
  by_contra! he
  have h := (cut_increasing h0 (mul_pos s.left.gpos s.right.gpos).le he).trans_le hc
  rw [cut_value s ht] at h
  exact h.not_ge (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hd hg 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ hd hh 2)))

theorem high_of_small (s : Frame L) (ht : s.K*t = s.z)
    (hd : 0 ≤ d) (he : s.g ≤ d ∨ s.h ≤ d) (hu : d^2 ≤ hi)
    (hc : 0 ≤ cut (s.K^2-s.z^2) t d hi) : s.g*s.h ≤ hi := by
  have h0 : 0 ≤ t := nonneg_of_mul_nonneg_right (s.marked.gpos.le.trans_eq ht.symm) s.Kpos
  by_contra! hw
  have h := hc.trans_lt (cut_increasing h0 ((sq_nonneg _).trans hu) hw)
  rw [cut_value s ht] at h
  apply h.not_ge
  rcases he with hg|hh
  · have hl : d < s.h := by
      by_contra! hx
      exact hw.not_ge ((mul_le_mul hg hx s.right.gpos.le hd).trans (by rwa [← sq]))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ s.left.gpos.le hg 2))
      (sub_nonneg.mpr (pow_le_pow_left₀ hd hl.le 2))
  · have hl : d < s.g := by
      by_contra! hx
      exact hw.not_ge ((mul_le_mul hx hh s.right.gpos.le hd).trans (by rwa [← sq]))
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (pow_le_pow_left₀ hd hl.le 2))
      (sub_nonpos.mpr (pow_le_pow_left₀ s.right.gpos.le hh 2))

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Compression
