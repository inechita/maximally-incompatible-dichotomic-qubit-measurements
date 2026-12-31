import QubitMeasurements.Seven.TenJCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint

noncomputable section
open Compression
set_option maxHeartbeats 3400000


/-!
# Uniform marked prisms

Keep the whole axial parameter as a quartic. Only the three marked
coordinates are enclosed by intervals. The quadratic part of the
numerator is bounded before subtracting the common height debit.
-/

structure Prism where
  i : ℝ
  I : ℝ
  j : ℝ
  J : ℝ
  u : ℝ
  U : ℝ

namespace Prism

variable (c : Prism)

def f := c.i+c.j
def F := c.I+c.J
def q := 2*c.i*c.j
def P := 2*c.I*c.J
def Z := c.f^2-c.P*c.U
def T := c.F^2-c.q*c.u
def B := c.F*c.J-c.q*c.u
def H := 2*(c.U-c.f*c.j)*c.B
def Y := 2*(c.u-c.F*c.J)*(c.u*(1-c.T)-c.B*(1-c.u))
def M (d : ℝ) := 2*((1-c.T)*c.u*(c.u-c.P))*d*c.Z
def N (d a : ℝ) :=
  c.H*(d^2*c.T*(1-a^2-c.Z)+(2*c.U-c.u^2-c.Z))-2*d*c.Z*a*c.Y

def Inside (A b s : ℝ) : Prop :=
  c.i ≤ A ∧ A ≤ c.I ∧ c.j ≤ b ∧ b ≤ c.J ∧ c.u ≤ s ∧ s ≤ c.U

def Safe : Prop :=
  0 ≤ c.i ∧ 0 ≤ c.j ∧ 0 ≤ c.u ∧ c.P < c.u ∧ c.F*c.J ≤ c.u ∧
  0 < c.Z ∧ c.T < 1 ∧ 0 ≤ c.u*(1-c.T)-c.B*(1-c.u)

variable {c} {A b s a K z d : ℝ}

/-- The mark bounds are independent of the chosen axial price. -/
theorem budget (hc : c.Safe) (hi : c.Inside A b s) (hd : Domain a K z A b s)
    (hdz : 0 ≤ 1-a^2-z^2) (hp : 0 < d) :
    c.Z ≤ z^2 ∧ z^2 ≤ c.T ∧ 0 < c.M d ∧
    c.M d ≤ scale (z^2) (2*A*b) s d ∧
    limit a (z^2) (A+b) b (2*A*b) s d ≤ c.N d a := by
  obtain ⟨hi₀,hj₀,hu,hP,hs,hZ,hT,hY⟩ := hc
  obtain ⟨hi,hI,hj,hJ,hl,hr⟩ := hi
  have hA := hi₀.trans hi
  have hb := hj₀.trans hj
  have hu' := hu.trans hl
  have hf : c.f ≤ A+b := add_le_add hi hj
  have hF : A+b ≤ c.F := add_le_add hI hJ
  have hfp : 0 ≤ c.f := add_nonneg hi₀ hj₀
  have hx := hfp.trans hf
  have hq : c.q ≤ 2*A*b :=
    mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num)) hj hj₀
      (mul_nonneg (by norm_num) hA)
  have hQ : 2*A*b ≤ c.P :=
    mul_le_mul (mul_le_mul_of_nonneg_left hI (by norm_num)) hJ hb
      (mul_nonneg (by norm_num) (hA.trans hI))
  have hq₀ : 0 ≤ c.q := by unfold q; positivity
  have hq₁ := hq₀.trans hq
  have he := mul_le_mul hq hl hu hq₁
  have he' := mul_le_mul hQ hr hu' (hq₁.trans hQ)
  have hz : c.Z ≤ z^2 := by rw [hd.length]; exact sub_le_sub (pow_le_pow_left₀ hfp hf 2) he'
  have ht : z^2 ≤ c.T := by rw [hd.length]; exact sub_le_sub (pow_le_pow_left₀ hx hF 2) he
  have H₁ := mul_le_mul hf hj hj₀ hx
  have H₂ := mul_le_mul hF hJ hb (hx.trans hF)
  have hu₀ := (hq₁.trans hQ).trans_lt hP
  have hs₀ := sub_pos.mpr hP
  have ht₀ := sub_pos.mpr hT
  have ht₁ := sub_le_sub_left ht (1:ℝ)
  have hz₀ := sq_nonneg z
  have hmp : 0 < c.M d := by unfold M; positivity
  refine ⟨hz,ht,hmp,?_,?_⟩
  · unfold M scale factor
    have h1 := mul_le_mul ht₁ hl hu (ht₀.le.trans ht₁)
    have h2 := mul_le_mul h1 (sub_le_sub hl hQ) hs₀.le
      (mul_nonneg (ht₀.le.trans ht₁) hu')
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
      (show (0:ℝ) ≤ 2 by norm_num)) hp.le
    have hp₀ : 0 ≤ 2*((1-c.T)*c.u*(c.u-c.P))*d := by positivity
    exact mul_le_mul h3 hz hZ.le (hp₀.trans h3)
  have h4 := sub_le_sub H₂ he
  have h5 : 0 ≤ (A+b)*b-2*A*b*s := by
    linarith only [mul_le_mul_of_nonneg_left hd.sign.le hq₁,
      mul_le_mul_of_nonneg_right hd.order.le hb]
  have h6 := sub_nonneg.mpr ((H₂.trans hs).trans hl)
  have h7 := sub_le_sub hr H₁
  have h8 := sub_le_sub hl H₂
  have hB : 0 ≤ c.B := h5.trans h4
  have hH : headroom (A+b) b (2*A*b) s ≤ c.H :=
    mul_le_mul (mul_le_mul_of_nonneg_left h7 (by norm_num : (0:ℝ) ≤ 2)) h4 h5
      (mul_nonneg (by norm_num) (h6.trans h7))
  have hH₀ : 0 ≤ c.H := mul_nonneg (mul_nonneg (by norm_num) (h6.trans h7)) hB
  have hφ := mul_le_mul hl ht₁ ht₀.le hu'
  have hψ := mul_le_mul h4 (sub_le_sub_left hl (1:ℝ)) (sub_nonneg.mpr hd.sign.le) hB
  have hY' : c.Y ≤ debit (z^2) (A+b) b (2*A*b) s :=
    mul_le_mul (mul_le_mul_of_nonneg_left h8 (by norm_num : (0:ℝ) ≤ 2))
      (sub_le_sub hφ hψ) hY (mul_nonneg (by norm_num) h6)
  have hY₀ : 0 ≤ c.Y := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs)) hY
  have hT₀ := hz₀.trans ht
  have hn := mul_le_mul (mul_le_mul_of_nonneg_left ht (sq_nonneg d))
    (sub_le_sub_left hz (1-a^2)) hdz (mul_nonneg (sq_nonneg d) hT₀)
  have hd' := sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left hr
    (by norm_num : (0:ℝ) ≤ 2)) (pow_le_pow_left₀ hu hl 2)) hz
  have hpos := add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg d) hz₀) hdz) hd.disc.le
  have ha : 0 ≤ a := by linarith only [hd.axis]
  refine sub_le_sub (mul_le_mul hH (add_le_add hn hd') hpos hH₀) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*d by positivity)) ha) hY' hY₀ (by positivity)

def bill (c : Prism) (d p v w a : ℝ) := surplus a c.F (v+w*a^2) p (c.M d) (c.N d a)
def Test (c : Prism) (l h d p v w : ℝ) : Prop :=
  let g := c.bill d p v w
  Samples (g l) (g ((3*l+h)/4)) (g ((l+h)/2)) (g ((l+3*h)/4)) (g h)

variable {l h p v w : ℝ}

theorem Test.pass (ht : c.Test l h d p v w) (ha : l ≤ a) (hb : a ≤ h) :
    0 ≤ surplus a c.F (v+w*a^2) p (c.M d) (c.N d a) := by
  let n₀ := c.H*(d^2*c.T*(1-c.Z)+(2*c.U-c.u^2-c.Z))
  let n₁ := -2*d*c.Z*c.Y
  let n₂ := -(c.H*d^2*c.T)
  have he (x : ℝ) : c.N d x = n₀+n₁*x+n₂*x^2 := by
    unfold N n₀ n₁ n₂
    ring
  obtain ⟨c₀,c₁,c₂,c₃,c₄,hq⟩ := surplus_coefficients c.F p (c.M d) v w n₀ n₁ n₂
  dsimp only [Test,bill] at ht
  simp only [he,hq] at ht
  rw [he,hq]
  exact (poly_samples ha hb ht).le

variable {L : ℝ}

/-- Two independent prices cover the full mass range, including ties. -/
def Panel (c : Prism) (l h k k' m n d p p' w W r : ℝ) : Prop :=
  c.Safe ∧ 0 ≤ l ∧ 0 < k ∧ 0 < k' ∧ 0 ≤ m ∧ 0 ≤ n ∧ 0 < d ∧
  0 < p ∧ 0 < p' ∧ 0 < w ∧ 0 < r ∧ c.F+h ≤ 47767/25000 ∧
  k^2+h^2 ≤ 1 ∧ 1 ≤ k'^2+l^2 ∧ m^2 ≤ c.Z ∧ c.T ≤ n^2 ∧
  w^2 ≤ (5/19)^2*(k^2-c.T-2*(n/k)*w-(5/19)^2) ∧
  1-c.Z-2*(m/k')*w ≤ W ∧
  c.Test l h d p (W+r+w^2/r) (1+W/r) ∧
  c.Test l h d p' (2-2*m) (2+2*m/(1+k))

theorem Panel.reject {k k' m n p' W r : ℝ} (e : Flow L) (hwin : Window e.toFrame)
    (hc : c.Panel l h k k' m n d p p' w W r)
    (hb : c.Inside e.marked.α e.marked.β (e.marked.β*e.ξ))
    (hl : l ≤ e.a) (hh : e.a ≤ h) : L < benchmark := by
  by_contra! high
  obtain ⟨hs,h₀,hk,hk',hm,hn,hd,hp,hp',hw,hr,hc',hi,hj,hlo,hhi,hw',hW,lo,up⟩ := hc
  have H := domain e hwin high
  have ha := e.apos
  have hK := e.Kpos
  have hζ := e.marked.gpos
  have hz : 0 ≤ 1-e.a^2-e.z^2 := by linarith only [e.circle,e.marked.cpos]
  obtain ⟨hzl,hzu,hM,hscale,hlimit⟩ := budget hs hb H hz hd
  have hza : m ≤ e.z := by nlinarith only [hζ,hlo,hzl]
  have hzb : e.z ≤ n := by nlinarith only [hn,hhi,hzu]
  have hk₀ : k ≤ e.K := by nlinarith only [hk,hi,e.circle,hK,hh,ha]
  have hk₁ : e.K ≤ k' := by nlinarith only [hk',hj,e.circle,hK,hl,h₀]
  have ht := div_le_div₀ hn hzb hk hk₀
  have ht' := div_le_div₀ hζ.le hza hK hk₁
  have hcut : Compression.cut (e.K^2-e.z^2) (e.z/e.K) (5/19) w ≤ 0 := by
    unfold Compression.cut Compression.base
    linarith only [hw',hzu,mul_le_mul_of_nonneg_right ht hw.le,pow_le_pow_left₀ hk.le hk₀ 2]
  have hv : 1-e.z^2-2*(e.z/e.K)*w ≤ W := by
    linarith only [hW,hzl,mul_le_mul_of_nonneg_right ht' hw.le]
  obtain ⟨hg,_,hh'⟩ := hwin.floors high
  have he {V : ℝ} := two_ends (V := V) e.toFrame (mul_div_cancel₀ e.z hK.ne')
    hcut hg.le hh'.le hv hr
  have hmass := mul_le_mul_of_nonneg_right hscale (add_pos e.left.qpos e.right.qpos).le
  have hN := hmass.trans ((height_bound e hd).2.trans hlimit)
  have hf : e.marked.cost ≤ c.F := add_le_add hb.2.1 hb.2.2.2.1
  have hs₁ : 0 ≤ 47767/25000-c.F-e.a := by linarith only [hc',hh]
  have hs₂ := pow_le_pow_left₀ hs₁ (sub_le_sub (sub_le_sub_left hf (47767/25000)) (le_refl e.a)) 2
  have endTest {v u t : ℝ} (hV : (Compression.mass e.a e.g+Compression.mass e.a e.h)^2 ≤ v+u*e.a^2)
      (ht₀ : 0 < t) (htest : c.Test l h d t v u) : False := by
    apply sufficient e hwin high ht₀ hM hN hV
    have htest' := htest.pass hl hh
    unfold surplus at htest' ⊢
    linarith only [htest',mul_le_mul_of_nonneg_left hs₂ (show 0 ≤ 2*t*c.M d by positivity)]
  rcases le_total (W+r+w^2/r+(1+W/r)*e.a^2) (4*e.a^2+2*e.K*(e.K-e.z)) with h₁|h₁
  · refine endTest ((he h₁ le_rfl).trans ?_) hp' up
    have hku : e.K ≤ 1 := by nlinarith only [e.circle,sq_nonneg e.a]
    have hch : (1-e.K)*(1+k) ≤ e.a^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hk₀) (sub_nonneg.mpr hku),e.circle]
    have hch' : 2*m*(1-e.K) ≤ 2*m/(1+k)*e.a^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ)<1+k)]
      linarith only [mul_le_mul_of_nonneg_left hch hm]
    linarith only [e.circle,mul_le_mul_of_nonneg_left hza hK.le,hch']
  · exact endTest (he le_rfl h₁) hp lo

def patch : Prism := ⟨14/100,15/100,22/100,23/100,47/100,50/100⟩

set_option maxHeartbeats 13000000 in
theorem patch_ok :
    patch.Panel (77/1000) (2/5) (916/1000) 1 (308/1000) (34/100)
      (5/2) (6/5) (6/5) (18/100) (796/1000) (35/100) := by
  norm_num [Panel,Safe,Test,bill,Samples,surplus,N,M,H,Y,B,Z,T,q,P,F,f,patch]

theorem patch_strict (e : Flow L) (hw : Window e.toFrame)
    (hb : patch.Inside e.marked.α e.marked.β (e.marked.β*e.ξ)) :
    L < benchmark := by
  by_contra! high
  have hd := domain e hw high
  have ha := pow_le_pow_left₀ e.apos.le hd.high.le 2
  have hu : e.a ≤ 2/5 := by nlinarith only [ha,e.apos,e.circle]
  exact high.not_gt (patch_ok.reject e hw hb hd.axis.le hu)

end Prism

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
