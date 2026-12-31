import QubitMeasurements.Seven.TenTwinScalar

/-! The six contact rows controlled by one split side and its complement. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Twin

local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1000000

/-- The two split columns have sum g, difference z and total length f.
The complementary base sum is b. -/
structure Side (g z b w : V) (f : ℝ) : Prop where
  axis : 0 < ‖w‖
  pos : 0 < f
  along : ⟪z,w⟫ = ‖z‖ * ‖w‖
  height : f^2 = 2 * ‖z‖ * (‖z‖ + ‖w‖)
  chord : ‖g‖^2 = f^2 - ‖z‖^2
  base : ‖g‖^2 + ‖b‖^2 = 1 - ‖w‖^2
  gb : ⟪g,b⟫ = 0
  gw : ⟪g,w⟫ = 0
  bw : ⟪b,w⟫ = 0

/-- Every row derivative is measured against its own oriented contact. -/
structure Rates (g z b w d e j l : V) (r : ℝ) : Prop where
  pp : ⟪g+b+w,d+j+l⟫ = r
  pm : ⟪g+b-w,d+j-l⟫ = r
  mp : ⟪g-b+w,d-j+l⟫ = r
  mm : ⟪g-b-w,d-j-l⟫ = r
  ep : ⟪z+w+b,e+l+j⟫ = r
  em : ⟪z+w-b,e+l-j⟫ = r

theorem fixed (g z b w : V) : Rates g z b w 0 0 0 0 0 := by
  constructor <;> simp

noncomputable def turn (g b : V) : V := ‖b‖^2 • g - ‖g‖^2 • b
noncomputable def liftTurn (g z b : V) (f : ℝ) : V := (2 * (‖g‖^2 * ‖b‖^2) / f^2) • z
noncomputable def slide (z : V) (f : ℝ) : V := (-(1-2*(‖z‖/f)^2)) • z

variable {g z b w : V} {f : ℝ}

theorem from_bases {x y : V}
    (hp : 0 < ‖w‖) (hx : 0 < ‖x‖) (hy : ‖x‖ = ‖y‖)
    (hal : ⟪x-y,w⟫ = ‖x-y‖ * ‖w‖)
    (hh : (‖x‖+‖y‖)^2 = 2 * ‖x-y‖ * (‖x-y‖ + ‖w‖))
    (pp : ‖x+y+b+w‖^2 = 1) (pm : ‖x+y+b-w‖^2 = 1)
    (mp : ‖x+y-b+w‖^2 = 1) (mm : ‖x+y-b-w‖^2 = 1) :
    Side (x+y) (x-y) b w (‖x‖+‖y‖) := by
  have H (v : V) (h : ‖v+w‖^2 = 1) (k : ‖v-w‖^2 = 1) :
      ‖v‖^2 = 1 - ‖w‖^2 ∧ ⟪v,w⟫ = 0 := by
    rw [norm_add_sq_real] at h
    rw [norm_sub_sq_real] at k
    constructor <;> linarith only [h,k]
  obtain ⟨h₁,h₂⟩ := H _ pp pm
  obtain ⟨h₃,h₄⟩ := H _ mp mm
  rw [norm_add_sq_real] at h₁
  rw [norm_sub_sq_real] at h₃
  rw [inner_add_left] at h₂
  rw [inner_sub_left] at h₄
  refine ⟨hp, add_pos_of_pos_of_nonneg hx (norm_nonneg _), hal, hh, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_add_sq_real,norm_sub_sq_real,hy]; ring
  all_goals linarith only [h₁,h₂,h₃,h₄]

namespace Side

theorem ratio_sq (h : Side g z b w f) :
    (1-2*(‖z‖/f)^2)*f^2 = 2*‖w‖*‖z‖ := by
  have hf := h.pos
  calc
    _ = f^2-2*‖z‖^2 := by field_simp
    _ = _ := by linarith only [h.height]

theorem ratio (h : Side g z b w f) :
    0 < ‖z‖/f ∧ 0 < 1-2*(‖z‖/f)^2 ∧ f*(1-2*(‖z‖/f)^2) = 2*‖w‖*(‖z‖/f) := by
  have hf := h.pos
  have hz : 0 < ‖z‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro e
    have hh := h.height
    rw [← e] at hh
    linarith only [hh,sq_pos_of_pos hf]
  have he : f*(1-2*(‖z‖/f)^2) = 2*‖w‖*(‖z‖/f) := by
    apply mul_right_cancel₀ hf.ne'
    rw [mul_assoc (2*‖w‖), div_mul_cancel₀ _ hf.ne']
    linarith only [h.ratio_sq]
  refine ⟨div_pos hz hf,?_,he⟩
  apply pos_of_mul_pos_right _ hf.le
  rw [he]
  exact mul_pos (mul_pos (by norm_num) h.axis) (div_pos hz hf)

theorem perp (h : Side g z b w f) (v : V) (hv : ⟪v,w⟫ = 0) : ⟪v,z⟫ = 0 := by
  have he : ‖w‖ • z = ‖z‖ • w := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right, h.along]
    ring
  have e := congrArg (fun u : V => ⟪v,u⟫) he
  change ⟪v, ‖w‖ • z⟫ = ⟪v, ‖z‖ • w⟫ at e
  rw [real_inner_smul_right,real_inner_smul_right,hv,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left h.axis.ne'

theorem axial (h : Side g z b w f) :
    Rates g z b w 0 (slide z f) 0 w (‖w‖^2) := by
  have e : (1-2*(‖z‖/f)^2)*(‖z‖^2+‖z‖*‖w‖) = ‖w‖*‖z‖ := by
    have k := h.ratio_sq
    rw [h.height] at k
    linarith only [k]
  have hn : ⟪z+w,slide z f + w⟫ = ‖w‖^2 := by
    rw [slide,inner_add_right,real_inner_smul_right,inner_add_left,inner_add_left,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm z w,h.along]
    linarith only [e]
  have hb : ⟪b,slide z f + w⟫ = 0 := by
    simp [slide,inner_add_right,real_inner_smul_right,h.perp b h.bw,h.bw]
  constructor
  · simp [inner_add_left,h.gw,h.bw]
  · simp [inner_add_left,inner_sub_left,h.gw,h.bw]
  · simp [inner_add_left,inner_sub_left,h.gw,h.bw]
  · simp [inner_sub_left,h.gw,h.bw]
  · rw [add_zero,inner_add_left,hn,hb,add_zero]
  · rw [sub_zero,inner_sub_left,hn,hb,sub_zero]

theorem axial_price (h : Side g z b w f) :
    ⟪z,slide z f⟫ / f = -(2*‖w‖*(‖z‖/f)^3) := by
  have hf := h.pos
  rw [slide,real_inner_smul_right,real_inner_self_eq_norm_sq]
  calc
    _ = -(f*(1-2*(‖z‖/f)^2)*(‖z‖/f)^2) := by field_simp
    _ = _ := by rw [h.ratio.2.2]; ring

theorem turn_products (h : Side g z b w f) :
    ⟪g,turn g b⟫ = ‖g‖^2*‖b‖^2 ∧ ⟪b,turn g b⟫ = -(‖g‖^2*‖b‖^2) ∧
    ⟪w,turn g b⟫ = 0 ∧ ⟪z,turn g b⟫ = 0 := by
  have k : ⟪turn g b,w⟫ = 0 := by
    simp [turn,inner_sub_left,real_inner_smul_left,h.gw,h.bw]
  refine ⟨?_,?_,by rw [real_inner_comm,k],by rw [real_inner_comm,h.perp _ k]⟩
  · rw [turn,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,h.gb]; ring
  · rw [turn,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_comm g b,h.gb]; ring

theorem angular (h : Side g z b w f) :
    Rates g z b w (turn g b) (liftTurn g z b f) (turn g b) 0 0 := by
  obtain ⟨hg,hb,hw,hz⟩ := h.turn_products
  have he : ⟪z+w,liftTurn g z b f⟫ = ‖g‖^2*‖b‖^2 := by
    have hf := h.pos
    rw [liftTurn,real_inner_smul_right,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_comm z w,h.along]
    calc
      _ = (2 * (‖g‖^2 * ‖b‖^2) / f^2) * (f^2/2) := by
        congr 1
        linarith only [h.height]
      _ = _ := by field_simp
  have hj : ⟪b,liftTurn g z b f⟫ = 0 := by
    simp [liftTurn,real_inner_smul_right,h.perp b h.bw]
  have hm : ⟪z+w,turn g b⟫ = 0 := by rw [inner_add_left,hz,hw,add_zero]
  constructor
  · rw [add_zero,inner_add_right,inner_add_left,inner_add_left,hg,hb,hw]; ring
  · rw [sub_zero,inner_add_right,inner_sub_left,inner_add_left,hg,hb,hw]; ring
  · simp
  · simp
  · rw [add_zero,inner_add_left,inner_add_right,inner_add_right,he,hj,hm,hb]; ring
  · rw [add_zero,inner_sub_left,inner_sub_right,inner_sub_right,he,hj,hm,hb]; ring

theorem strict {L : ℝ} (h : Side g z b w f) (hl : 9/5 ≤ L)
    (hp : (⟪g,turn g b⟫ + ⟪z,liftTurn g z b f⟫)/f ≤ ‖turn g b‖) :
    1 < ‖w‖ * L + 4 * (‖z‖/f)^3 := by
  obtain ⟨ht,hd,he⟩ := h.ratio
  have hf := h.pos
  refine strict_axial h.axis ht hd he ?_ hl
  have hc : ‖g‖^2 = f^2*(1-(‖z‖/f)^2) := by
    rw [h.chord]
    field_simp
  refine angular_bound (g := ‖g‖^2) (b := ‖b‖^2) (q := ‖turn g b‖)
    hf hd (sq_nonneg _) hc h.base ?_ ?_
  · rw [h.turn_products.1, liftTurn, real_inner_smul_right, real_inner_self_eq_norm_sq] at hp
    refine le_trans (le_of_eq ?_) hp
    field_simp
  · rw [turn,norm_sub_sq_real,norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _),real_inner_smul_right,real_inner_smul_left,h.gb,← h.base]
    ring

end Side
end QubitSettings.Seven.Census.Deletion.Ten.Twin
