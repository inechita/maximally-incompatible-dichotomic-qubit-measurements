import QubitMeasurements.Seven.OmitWindow

/-! Recover the next pair-product and length bounds from the axis variance. The same radius controls all three pairs. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def mid := Real.sqrt 3 / 9

theorem mid_range : 19244/100000 ≤ mid ∧ mid ≤ 19246/100000 := by
  unfold mid
  constructor <;> nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

structure Step (v s R M : ℝ) : Prop where
  lo : 11 ≤ R
  hi : R ≤ 47
  max : 19246/100000 ≤ M
  room : v ≤ (M-19246/100000)^2
  rad : 0 ≤ s
  small : 2*s ≤ 19244/100000
  wide : v ≤ 2*s^2
  pair : R = 47 ∨ 1 ≤ R*(19244/100000-s)^2

variable {v s R M a b : ℝ} {x : Fin 7 → V3}

theorem Step.length (w : Step v s R M) (h : (a-mid)^2 ≤ v) : a ≤ M := by
  have hl := sub_nonneg.mpr w.max
  have hh := (sq_le_sq₀ (abs_nonneg (a-mid)) hl).mp
    (by rw [sq_abs]; exact h.trans w.room)
  linarith only [(le_abs_self _).trans hh,mid_range.2]

theorem Step.product (w : Step v s R M) (h : (a-mid)^2+(b-mid)^2 ≤ v)
    (hb : 1 ≤ 47*(a*b)) : 1 ≤ R*(a*b) := by
  rcases w.pair with he|he
  · rwa [he]
  have ht : 2*mid-(a+b) ≤ 2*s := by
    have hs : (2*mid-(a+b))^2 ≤ (2*s)^2 := by
      linarith only [h,w.wide,sq_nonneg (a-b)]
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by linarith only [w.rad] :
      0 ≤ 2*s)).mp (by rw [sq_abs]; exact hs))
  have ha : (19244/100000-2*s)^2 ≤ (a+b-mid)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr w.small) (by linarith only [ht,mid_range.1]) 2
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [w.lo] : 0 ≤ R))
  linarith only [ha,h,w.wide,pow_le_pow_left₀ (by norm_num) mid_range.1 2]

theorem Step.window (w : Step v s R M) (z : Zone x) (h : variance x ≤ v) :
    Window x R M := by
  have ha : (‖x 0‖-mid)^2+(‖x 1‖-mid)^2+(‖x 2‖-mid)^2 ≤ v := h
  have h0 := sq_nonneg (‖x 0‖-mid)
  have h1 := sq_nonneg (‖x 1‖-mid)
  have h2 := sq_nonneg (‖x 2‖-mid)
  have c := z.block
  refine ⟨⟨c.first,c.second,c.third,c.trace,c.small,c.x,c.y,c.z,
    w.product ?_ c.xy,w.product ?_ c.yz,w.product ?_ c.zx,w.lo,w.hi⟩,
    w.length ?_,w.length ?_,w.length ?_⟩
  all_goals linarith only [ha,h0,h1,h2]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
