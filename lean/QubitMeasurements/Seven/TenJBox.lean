import QubitMeasurements.Seven.TenJStripSound

/-! Exact domain pruning for rectangular boxes in the three free coordinates.
All endpoints are included. A discarded box must contradict a strict
constraint of the native chart. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
noncomputable section
set_option maxHeartbeats 6000000

structure Box where
  k : ℚ
  K : ℚ
  r : ℚ
  R : ℚ
  w : ℚ
  W : ℚ

namespace Box

def v (c : Box) := c.r+c.w*(1-c.r)
def V (c : Box) := c.R+c.W*(1-c.R)
def f (c : Box) := c.r+c.v
def F (c : Box) := c.R+c.V

def Guard (c : Box) : Prop :=
  0 ≤ c.k ∧ 0 ≤ c.r ∧ c.R ≤ 1 ∧ 0 ≤ c.w ∧ c.W ≤ 1 ∧
    (47/100 ≤ c.k*c.v ∨ 4/5 ≤ c.k*c.f ∨
      c.K*c.R ≤ 77/1000 ∨ c.K*c.F ≤ 293/1000 ∨
      1 ≤ 2*c.v*c.k^2 ∨ 2*c.V*c.K^2 ≤ 146/1000 ∨
      4*c.V ≤ c.f^2+4*(1-c.R)*c.v^2*c.k^2 ∨
      c.F^2 ≤ 4*c.r*c.v^2*c.k^2)

instance (c : Box) : Decidable c.Guard := by unfold Guard; infer_instance

def InBox (c : Box) (k r w : ℝ) : Prop :=
  c.k ≤ k ∧ k ≤ c.K ∧ c.r ≤ r ∧ r ≤ c.R ∧ c.w ≤ w ∧ w ≤ c.W

variable {a K z k r b w : ℝ} {c : Box}

theorem squeeze (hR : (c.R:ℝ) ≤ 1) (hc : Cube a K z k r b w) (g : InBox c k r w) :
    c.v ≤ b ∧ b ≤ c.V := by
  obtain ⟨_,_,hr,hr',hw,hw'⟩ := g
  unfold v V
  push_cast
  rw [hc.link]
  have ht := hc.order.trans_le hc.top
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hc.weak),
      mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (hr.trans ht.le))]
  · linarith only [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hc.weak),
      mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hR)]

theorem Guard.reject (g : c.Guard) (hc : Cube a K z k r b w) (hi : InBox c k r w) :
    False := by
  have side : 0 ≤ (c.k:ℝ) ∧ 0 ≤ (c.r:ℝ) ∧ (c.R:ℝ) ≤ 1 ∧
      0 ≤ (c.w:ℝ) ∧ (c.W:ℝ) ≤ 1 ∧
    (47/100 ≤ (c.k:ℝ)*c.v ∨ 4/5 ≤ (c.k:ℝ)*c.f ∨
      (c.K:ℝ)*c.R ≤ 77/1000 ∨ (c.K:ℝ)*c.F ≤ 293/1000 ∨
      1 ≤ 2*(c.v:ℝ)*(c.k:ℝ)^2 ∨ 2*(c.V:ℝ)*(c.K:ℝ)^2 ≤ 146/1000 ∨
      4*(c.V:ℝ) ≤ (c.f:ℝ)^2+4*(1-(c.R:ℝ))*(c.v:ℝ)^2*(c.k:ℝ)^2 ∨
      (c.F:ℝ)^2 ≤ 4*(c.r:ℝ)*(c.v:ℝ)^2*(c.k:ℝ)^2) := by
    unfold Guard at g
    have cv (x y : ℚ) : x ≤ y ↔ (x:ℝ) ≤ (y:ℝ) := by norm_cast
    simp only [cv] at g
    push_cast at g
    exact g
  obtain ⟨hk0,hr0,hR,hw0,_,bad⟩ := side
  obtain ⟨hb,hb'⟩ := squeeze hR hc hi
  obtain ⟨hk,hk',hr,hr',_,_⟩ := hi
  have hv : 0 ≤ (c.v:ℝ) := by
    unfold v
    push_cast
    exact add_nonneg hr0 (mul_nonneg hw0 (sub_nonneg.mpr (hr.trans (hr'.trans hR))))
  have hf : (c.f:ℝ) ≤ r+b := by unfold f; push_cast; exact add_le_add hr hb
  have hf' : r+b ≤ (c.F:ℝ) := by unfold F; push_cast; exact add_le_add hr' hb'
  have hf0 : 0 ≤ (c.f:ℝ) := by unfold f; push_cast; exact add_nonneg hr0 hv
  have hk0' := hk0.trans hk
  have hb0 := hv.trans hb
  have hr0' := hr0.trans hr
  have hK := hk0'.trans hk'
  have hV := hb0.trans hb'
  have hd : 0 < disc k r b w := by
    apply pos_of_mul_pos_right _ (sq_nonneg k)
    rw [← hc.discr]
    exact hc.domain.disc
  have eq : disc k r b w = 4*b-(r+b)^2-4*(1-r)*b^2*k^2 := by
    unfold disc
    rw [hc.link]
    ring
  rw [eq] at hd
  rcases bad with h|h|h|h|h|h|h|h
  · linarith only [h,mul_le_mul hk hb hv hk0',hc.domain.right]
  · linarith only [h,mul_le_mul hk hf hf0 hk0',hc.domain.upper]
  · linarith only [h,mul_le_mul hk' hr' hr0' hK,hc.domain.left]
  · linarith only [h,mul_le_mul hk' hf' (hf0.trans hf) hK,hc.domain.lower]
  · have h₁ : 2*(c.v:ℝ)*(c.k:ℝ)^2 ≤ 2*b*k^2 := by gcongr
    exact hc.domain.sign.not_ge (h.trans h₁)
  · have h₁ : 2*b*k^2 ≤ 2*(c.V:ℝ)*(c.K:ℝ)^2 := by gcongr
    exact hc.domain.floorS.not_ge (h₁.trans h)
  · have hr1 := hr'.trans hR
    have h₁ : 4*(1-(c.R:ℝ))*(c.v:ℝ)^2*(c.k:ℝ)^2 ≤ 4*(1-r)*b^2*k^2 := by gcongr
    linarith only [hd,h,hb',h₁,pow_le_pow_left₀ hf0 hf 2]
  · have h₁ : 4*(c.r:ℝ)*(c.v:ℝ)^2*(c.k:ℝ)^2 ≤ 4*r*b^2*k^2 := by gcongr
    have h₂ := hc.length
    unfold radial at h₂
    have h₃ : 0 < z := by linarith only [hc.domain.floorZ]
    have h₄ := pos_of_mul_pos_right (h₂ ▸ sq_pos_of_pos h₃ :
      0 < k^2*((r+b)^2-4*r*b^2*k^2)) (sq_nonneg _)
    linarith only [h,h₁,h₄,pow_le_pow_left₀ (hf0.trans hf) hf' 2]

end Box
end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
