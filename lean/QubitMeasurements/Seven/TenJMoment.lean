import QubitMeasurements.Seven.TenJDomain

/-!
# A moment test for both outer pairs

Use the strict rational lower bound on the competing score. Retain the
axis and the two marked lengths before replacing each of the other two
pairs by its mean. The variance term for either outer pair gives a
lower bound on its cost. Regularity then gives a merged-length floor.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint

noncomputable section
set_option maxHeartbeats 2100000
local notation "T₀" => (47767/25000 : ℝ)

def momentValue (a A b : ℝ) :=
  a^2+A^2+b^2+(T₀-a-A-b)^2/4+2*T₀^2/3

def Moment (a A b : ℝ) : Prop := momentValue a A b < 3

def Pressure (a A b c : ℝ) : Prop :=
  momentValue a A b + (c-(T₀-a-A-b)/2)^2 < 3

def outerCost (a c : ℝ) := a^2+c^2/2+(T₀-a-c)^2/4+2*T₀^2/3

/-- Either use the tangent to the unmarked cost bound or keep the two
marked lengths and use the lower half of the remaining variance ball. -/
def CostGate (a A b c : ℝ) : Prop :=
  (∃ y : ℝ, 3*c+y ≤ T₀ ∧ 3 ≤ outerCost y c + (5*y+c-T₀)*(a-y)/2) ∨
  (2*c ≤ T₀-a-A-b ∧ 3 ≤ momentValue a A b + (c-(T₀-a-A-b)/2)^2)

/-- A certificate for a common floor on the two outer merged lengths.
The fallback uses the already checked 5/19 bound. -/
def Floor (a A b d : ℝ) : Prop :=
  0 ≤ d ∧ (d ≤ 5/19 ∨ ∃ c r : ℝ, 0 < c ∧ 0 < r ∧
    d^2 ≤ r^2+2*a*r ∧ d^2+r^2 ≤ c^2 ∧ CostGate a A b c)

variable {a A b K g z L d t c : ℝ}

theorem pair_pressure (p : Pair a K g) (q : Pair a K z)
    (hl : benchmark ≤ L) (hq : 293/1000 < q.cost)
    (he : L = a+A+b+p.cost+q.cost)
    (hs : a^2+A^2+b^2+p.α^2+p.β^2+q.α^2+q.β^2+2/3*L^2 ≤ 3) :
    Pressure a A b p.cost := by
  have ht := Thirteen.A4.benchmark_lower.trans_le hl
  have hu : L ≤ 11/5 := by
    by_contra! h
    linarith only [hs,pow_lt_pow_left₀ h (by norm_num) (by decide : (2 : ℕ) ≠ 0),
      sq_nonneg a,sq_nonneg A,sq_nonneg b,sq_nonneg p.α,sq_nonneg p.β,
      sq_nonneg q.α,sq_nonneg q.β]
  have hr : 0 ≤ T₀-a-A-b-p.cost := by linarith only [hu,he,hq]
  have hr' : T₀-a-A-b-p.cost ≤ q.cost := by linarith only [ht,he]
  have hk := pow_le_pow_left₀ hr hr' 2
  have hL := pow_lt_pow_left₀ ht (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  unfold Pressure momentValue
  unfold Pair.cost at hk ⊢
  linarith only [hk,hL,hs,sq_nonneg (p.α-p.β),sq_nonneg (q.α-q.β)]

theorem pressures (e : Flow L) (w : Window e.toFrame) (hl : benchmark ≤ L) :
    Pressure e.a e.marked.α e.marked.β e.left.cost ∧
    Pressure e.a e.marked.α e.marked.β e.right.cost := by
  have he := e.score
  unfold Pair.cost at he
  exact ⟨pair_pressure e.left e.right hl w.right.2.2.1
      (by unfold Pair.cost; linarith only [he]) (by linarith only [w.total]),
    pair_pressure e.right e.left hl w.left.2.2.1
      (by unfold Pair.cost; linarith only [he]) (by linarith only [w.total])⟩

theorem flow_moment (e : Flow L) (w : Window e.toFrame) (hl : benchmark ≤ L) :
    Moment e.a e.marked.α e.marked.β := by
  have h := (pressures e w hl).1
  unfold Pressure at h
  exact lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) h

theorem Pressure.basic (h : Pressure a A b t) : outerCost a t < 3 := by
  unfold Pressure momentValue at h
  unfold outerCost
  linarith only [h,sq_nonneg (A-b),sq_nonneg (2*(A+b)-(T₀-a-t))]

theorem CostGate.strict (hc : CostGate a A b c) (hp : Pressure a A b t) : c < t := by
  by_contra! he
  rcases hc with ⟨y,hy,h⟩|⟨hy,h⟩
  · have hb := hp.basic
    have hs := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr he)
    unfold outerCost at hb h
    linarith only [hb,h,hs,sq_nonneg (a-y),sq_nonneg (t-c),sq_nonneg (a-y+(t-c))]
  · have h₁ : 0 ≤ (T₀-a-A-b)/2-c := by linarith only [hy]
    have h₂ : (T₀-a-A-b)/2-c ≤ (T₀-a-A-b)/2-t := by linarith only [he]
    unfold Pressure at hp
    linarith only [hp,h,pow_le_pow_left₀ h₁ h₂ 2]

theorem Floor.for_pair (hd : Floor a A b d) (p : Pair a K g)
    (ha : 0 < a) (hs : 5/19 < g) (hp : Pressure a A b p.cost)
    (hr : p.gain ≤ rise a g*p.q) : d < g := by
  rcases hd with ⟨_,h|⟨c,r,hc,ht,h₁,h₂,hk⟩⟩
  · exact h.trans_lt hs
  · by_contra! he
    have hg := pow_le_pow_left₀ p.gpos.le he 2
    have bound := rise_cut p.gpos ha ht (hg.trans h₁)
    have hy := mul_le_mul_of_nonneg_left (p.height_cap ha.le) (rise_pos a p.gpos).le
    have h₃ := pow_lt_pow_left₀ (hk.strict hp) hc.le (by decide : (2 : ℕ) ≠ 0)
    unfold Pair.gain at hr
    linarith only [hg,h₂,bound,hy,h₃,hr]

theorem Floor.outer (e : Flow L) (w : Window e.toFrame) (hl : benchmark ≤ L)
    (hd : Floor e.a e.marked.α e.marked.β d) : d < e.g ∧ d < e.h := by
  obtain ⟨hg,_,hh⟩ := w.floors hl
  obtain ⟨hp,hq⟩ := pressures e w hl
  exact ⟨hd.for_pair e.left e.apos hg hp (Envelope.forced w hl).left,
    hd.for_pair e.right e.apos hh hq (e.right.regular e.apos.le e.regular).le⟩

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
