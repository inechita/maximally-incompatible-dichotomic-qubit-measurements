import QubitMeasurements.Seven.TenJAdaptive
import QubitMeasurements.Seven.TenJPrism

/-! A bounded polynomial domain for the four flow comparisons.

Write k = ξ/2, r = α/k and v = β/k. The share w = (v-r)/(1-r)
is in (0,1], including w = 1 at the weak price endpoint. Cancelling
1-r before estimating the height avoids a small denominator as the
marked lengths coalesce.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube

noncomputable section
open Compression
set_option maxHeartbeats 4000000

variable {L a K z A b s k r v w : ℝ}

theorem moment_support (h : Moment a A b) :
    17/50 < a + (A+b)/2 := by
  unfold Moment momentValue at h
  linarith only [h, sq_nonneg (a-((10*(9/40)-47767/25000)/3)),
    sq_nonneg (A-9/40),sq_nonneg (b-9/40),
    sq_nonneg (a+A+b-((10*(9/40)-47767/25000)/3+2*(9/40)))]

/-- The cap and moment cuts bound the price without a lower bound
on the difference between the two marked lengths. -/
theorem price_bounds (hd : Domain a K z A b s) (hm : Moment a A b)
    (hk : b ≤ k) (he : s = 2*b*k) : 27/100 < k ∧ k < 8/5 := by
  have hA : 0 < A := by linarith only [hd.left]
  have hb := hA.trans hd.order
  have hp := hb.trans_le hk
  constructor
  · have h₀ := mul_le_mul_of_nonneg_right hk hp.le
    by_contra! h
    linarith only [he,h₀,pow_le_pow_left₀ hp.le h 2,hd.floorS]
  by_contra! h
  have hs' : 16/5*b ≤ s := by linarith only [he,mul_le_mul_of_nonneg_left h hb.le]
  have hz : z^2 ≤ 2*b^2*(2-s) := by
    have hq := mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hd.order.le))
      (sub_nonneg.mpr hd.sign.le)
    linarith only [hd.length,hq,pow_le_pow_left₀ hA.le hd.order.le 2]
  have hq : a^2*s < 2*b^2*(1-s)^2 := by
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ 2-s by linarith only [hd.sign])
    linarith only [hd.cap,mul_le_mul_of_nonneg_right hz (sq_nonneg (1-s))]
  have hu : a^2 < (5/8)*b*(1-s)^2 := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [hq,mul_le_mul_of_nonneg_left hs' (sq_nonneg a)]
  let t := 3/16+(5/6)*b
  have ht : 0 < t := by unfold t; positivity
  have ht' : (5/8)*b ≤ t^2 := by
    unfold t
    linarith only [sq_nonneg (b-9/40)]
  have hh : a < t*(1-s) := by
    apply lt_of_pow_lt_pow_left₀ 2 (mul_pos ht (sub_pos.mpr hd.sign)).le
    rw [mul_pow]
    exact hu.trans_le (mul_le_mul_of_nonneg_right ht' (sq_nonneg (1-s)))
  have hf := hh.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hs' 1) ht.le)
  unfold t at hf
  linarith only [moment_support hm,hd.order,hf,sq_nonneg (b-37/160)]

def radial (k r v : ℝ) := (r+v)^2-4*r*v^2*k^2
def disc (k r v w : ℝ) := (1-r)*(4*v-w^2*(1-r)-4*v^2*k^2)
def coeff (r v s : ℝ) := (r+v)/2-r*s

structure Cube (a K z k r v w : ℝ) : Prop where
  domain : Domain a K z (r*k) (v*k) (2*v*k^2)
  moment : Moment a (r*k) (v*k)
  low : 27/100 < k
  high : k < 8/5
  left : 0 < r
  order : r < v
  top : v ≤ 1
  share : 0 < w
  weak : w ≤ 1
  link : v = r+w*(1-r)
  length : z^2 = k^2 * radial k r v
  discr : 2*(2*v*k^2)-(2*v*k^2)^2-z^2 = k^2 * disc k r v w

theorem regularize (hd : Domain a K z A b s) (hm : Moment a A b)
    (hk : b ≤ k) (he : s = 2*b*k) :
    ∃ r v w, A = r*k ∧ b = v*k ∧ s = 2*v*k^2 ∧ Cube a K z k r v w := by
  have hA : 0 < A := by linarith only [hd.left]
  have hp := (hA.trans hd.order).trans_le hk
  obtain ⟨hl,hu⟩ := price_bounds hd hm hk he
  let r := A/k
  let v := b/k
  have hr : A = r*k := (div_mul_cancel₀ _ hp.ne').symm
  have hv : b = v*k := (div_mul_cancel₀ _ hp.ne').symm
  have hs : s = 2*v*k^2 := by rw [he,hv]; ring
  have hr₀ : 0 < r := div_pos hA hp
  have hl' : r < v := div_lt_div_of_pos_right hd.order hp
  have hv' : v ≤ 1 := (div_le_one hp).mpr hk
  have ht := sub_pos.mpr (hl'.trans_le hv')
  let w := (v-r)/(1-r)
  have h₀ : 0 < w := div_pos (sub_pos.mpr hl') ht
  have h₁ : w ≤ 1 := (div_le_one ht).mpr (sub_le_sub hv' le_rfl)
  have hw : v = r+w*(1-r) := by
    rw [show w*(1-r) = v-r from div_mul_cancel₀ _ ht.ne']
    ring
  have hlen := hd.length
  rw [hr,hv,hs] at hd hlen
  rw [hr,hv] at hm
  have hz : z^2 = k^2*radial k r v := by rw [hlen]; unfold radial; ring
  refine ⟨r,v,w,hr,hv,hs,hd,hm,hl,hu,hr₀,hl',hv',h₀,h₁,hw,hz,?_⟩
  rw [hz,hw]
  unfold disc radial
  ring

/-- The equation holds before squaring, so the comparison below can keep
a non-strict guard without choosing a second square root. -/
theorem cancel_height {P f B j U : ℝ} (hs : 0 < s) (hp : P < s)
    (hx : 2*(s-f*b) = (2-w)*(s-P)) (hy : f*b-P*s = j*s)
    (he : z*liftPay a f b P s (z^2) 1 (1*B) = 1*headroom f b P s * U) :
    z*((1-z^2)*B+(2-w)*a*((1-z^2)-j*(1-s))) = (2-w)*j*U := by
  unfold liftPay headroom at he
  rw [hy,show s-f*b = (2-w)*(s-P)/2 by linarith only [hx]] at he
  apply mul_left_cancel₀ (mul_pos hs (sub_pos.mpr hp)).ne'
  linarith only [he]

theorem height (e : Flow L) (hr : e.marked.α = r*k) (hv : e.marked.β = v*k)
    (hs : e.marked.β*e.ξ = 2*v*k^2) (hc : Cube e.a e.K e.z k r v w) :
    let s := 2*v*k^2
    let j := coeff r v s
    e.z*((1-e.z^2)*(e.left.q+e.right.q)+(2-w)*e.a*((1-e.z^2)-j*(1-s))) =
      (2-w)*j*√((1-e.a^2-e.z^2)*(k^2*disc k r v w)) := by
  have he := e.j_identity 1
  rw [hs] at he
  dsimp only
  rw [← hc.discr]
  apply cancel_height _ _ _ _ he
  · linarith only [hc.domain.floorS]
  · have hk : 0 < k := by linarith only [hc.low]
    have hq := mul_pos (mul_pos (hc.left.trans hc.order) (sq_pos_of_pos hk))
      (sub_pos.mpr (hc.order.trans_le hc.top))
    unfold Pair.cross
    rw [hr,hv]
    linarith only [hq]
  · unfold Pair.cost Pair.cross
    rw [hr,hv,hc.link]
    ring
  · unfold Pair.cost Pair.cross coeff
    rw [hr,hv]
    ring

def gap (a f X : ℝ) := (47767/25000-a-f)^2-X^2+4*a^2

def Test (a z k r v w X : ℝ) : Prop :=
  let s := 2*v*k^2
  let j := coeff r v s
  let m := (X-2*a)*(2-w)
  let H := gap a ((r+v)*k) X * (1-z^2) + m*a*((1-z^2)-j*(1-s))
  0 ≤ H ∧ (m*j)^2*(1-a^2-z^2)*disc k r v w ≤ radial k r v*H^2

theorem guarded {m j H U D Z : ℝ} (hz : 0 < z) (hz' : z^2 = k^2*Z)
    (hu : U^2 = (1-a^2-z^2)*(k^2*D))
    (h : 0 ≤ H ∧ (m*j)^2*(1-a^2-z^2)*D ≤ Z*H^2) :
    m*j*U ≤ z*H := by
  apply le_of_sq_le_sq _ (mul_nonneg hz.le h.1)
  rw [mul_pow,mul_pow z,hz',hu]
  linarith only [mul_le_mul_of_nonneg_left h.2 (sq_nonneg k)]

theorem Test.bound {X : ℝ} (e : Flow L) (hr : e.marked.α = r*k)
    (hv : e.marked.β = v*k) (hs : e.marked.β*e.ξ = 2*v*k^2)
    (hc : Cube e.a e.K e.z k r v w)
    (ht : Test e.a e.z k r v w X) :
    (X-2*e.a)*(e.left.q+e.right.q) ≤ gap e.a e.marked.cost X := by
  have hz : 0 < 1-e.a^2-e.z^2 := by linarith only [e.circle,e.marked.cpos]
  have hs' : 0 < k^2*disc k r v w := by rw [← hc.discr]; exact hc.domain.disc
  have hu := Real.sq_sqrt (mul_pos hz hs').le
  have hm := guarded e.marked.gpos hc.length hu ht
  have hf : e.marked.cost = (r+v)*k := by unfold Pair.cost; rw [hr,hv]; ring
  have ht' : 0 < 1-e.z^2 := by linarith only [hz,sq_nonneg e.a]
  rw [hf]
  apply le_of_mul_le_mul_left _ (mul_pos e.marked.gpos ht')
  have he := height e hr hv hs hc
  dsimp only at he hm
  linarith only [hm,congrArg (fun x : ℝ => (X-2*e.a)*x) he]

/-- Two endpoint comparisons suffice, even if the product interval
collapses.  The lower product guard can use any proved moment floor. -/
def Cover (a K z k r v w : ℝ) : Prop :=
  ∃ d t lo X, Floor a (r*k) (v*k) d ∧ K*t = z ∧
    Compression.cut (K^2-z^2) t d lo ≤ 0 ∧ 0 ≤ X ∧
    Endpoint a (K^2-z^2) t X lo ∧ Endpoint a (K^2-z^2) t X (K*(K-z)/2) ∧
    Test a z k r v w X

theorem sound (e : Flow L) (h : Window e.toFrame)
    (hr : e.marked.α = r*k) (hv : e.marked.β = v*k)
    (hs : e.marked.β*e.ξ = 2*v*k^2) (hc : Cube e.a e.K e.z k r v w)
    (ht : Cover e.a e.K e.z k r v w) : L < benchmark := by
  by_contra! hl
  obtain ⟨d,t,lo,X,hd,ht,hcut,hX,hlo,hhi,htest⟩ := ht
  rw [← hr,← hv] at hd
  obtain ⟨hg,hh⟩ := hd.outer e h hl
  have he := low_of_floor e.toFrame ht hd.1 hg.le hh.le hcut
  have hm := envelope e.toFrame ht hX he (universal_high e.toFrame) hlo hhi
  have hp := htest.bound e hr hv hs hc
  unfold gap at hp
  have hpos : 0 < 47767/25000-e.a-e.marked.cost := by
    linarith only [h.axis.2,h.marked.2.2.2]
  have hmass := pow_le_pow_left₀ (add_pos (mass_pos e.apos.le e.left.gpos)
    (mass_pos e.apos.le e.right.gpos)).le hm 2
  have hsum : False := by
    have ht := Thirteen.A4.benchmark_lower.trans_le hl
    have hmore : 47767/25000-e.a-e.marked.cost < e.left.cost+e.right.cost :=
      by linarith only [ht,e.score]
    have hs := joint_rises e (Envelope.forced h hl).left
    linarith only [hs,hp,hmass,pow_lt_pow_left₀ hmore hpos.le (by decide : (2:ℕ) ≠ 0),
      mul_le_mul_of_nonneg_right hm (add_pos e.left.qpos e.right.qpos).le]
  exact hsum

open Displacement
local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The same closed polynomial test applies to all four native masks. -/
theorem reduction
    (check : ∀ a K z k r v w, Cube a K z k r v w →
      ¬ Prism.patch.Inside (r*k) (v*k) (2*v*k^2) → Cover a K z k r v w)
    {d : Site} {x : Fin 7 → V3} (hd : d ∈ flowSites) (h : Model d x) :
    normSum x < benchmark := by
  by_contra! hl
  obtain ⟨e,he⟩ := flow_chart hd h hl
  have hb : e.marked.β ≤ e.ξ/2 := by linarith only [e.lower]
  obtain ⟨r,v,w,hr,hv,hs,hc⟩ := regularize (domain e he.1 hl) (flow_moment e he.1 hl)
    hb (by ring)
  by_cases hi : Prism.patch.Inside e.marked.α e.marked.β (e.marked.β*e.ξ)
  · exact hl.not_gt (Prism.patch_strict e he.1 hi)
  rw [hs,hr,hv] at hi
  exact hl.not_gt (sound e he.1 hr hv hs hc (check _ _ _ _ _ _ _ hc hi))

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
