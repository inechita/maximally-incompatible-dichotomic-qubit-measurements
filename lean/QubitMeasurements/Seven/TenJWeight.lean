import QubitMeasurements.Seven.TenJMotion

/-!
# An axial lower bound with the marked share retained

The gradient of the outer pair minus the price of row 21 lies in a
circular cone. Both its exact projection and a scalar consequence are
recorded. The compensation argument uses every moving contact.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon
open Displacement
open Thirteen.A4 (row Directions)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2500000

variable {x u : Fin 7 → V} {p : Fin 64} {L M : V} {s ξ μ : ℝ}
  {S : Finset (Fin 64)} {d : Site}

theorem Ready.j_ball (h : Ready x p true L M) (hs : JRows S p)
    (hl : Live x S) (ho : normSum x = R 7)
    (hr : Reduced x u S 3 4 p 21 s ξ μ) :
    let G := u 1-u 2 - μ • row x 21
    h.frame.a * (h.frame.a + h.frame.left.q) * ‖G‖ ≤ inner ℝ G (x 0) := by
  let G := u 1-u 2 - μ • row x 21
  let b := h.frame.a * (h.frame.a + h.frame.left.q)
  change b * ‖G‖ ≤ inner ℝ G (x 0)
  by_cases hg : G = 0
  · rw [hg,norm_zero,inner_zero_left,mul_zero]
  have hp : 0 < ‖G‖ := norm_pos_iff.mpr hg
  have hb : 0 < b := mul_pos h.frame.apos (add_pos h.frame.apos h.frame.left.qpos)
  let v := b • G - ‖G‖ • x 0
  have htest := h.j_support hs hl ho hr v (by
    intro t ht hw
    have hi : inner ℝ (row x t) G ≤ ‖G‖ := by
      have e : ‖row x t‖ ≤ 1 := maxSignedSum_le_iff.mp hl.cap _
      exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_of_le_one_left hp.le e)
    have hn : b ≤ inner ℝ (row x t) (x 0) := (h.j_heights hs).2.2 t hw
    unfold v
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hi hb.le,mul_le_mul_of_nonneg_left hn hp.le])
  have ht : inner ℝ G v ≤ 0 := by
    unfold G
    rw [inner_sub_left,real_inner_smul_left]
    exact sub_nonpos.mpr htest
  unfold v at ht
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at ht
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht]

theorem j_no_swap (hd : d ∈ flowSites) : (¬ Active d.S 21 1) ∧ (¬ Active d.S 21 2) := by
  simp only [flowSites,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel

/-- Test along each component. Both single flips at row 21 are missing.
The test does not require an ordering of the two lengths. -/
theorem Ready.j_strict_norm (h : Ready x p true L M) (hs : JRows S p)
    (hl : Live x S) (ho : normSum x = R 7)
    (hr : Reduced x u S 3 4 p 21 s ξ μ)
    (hn : ¬ Active S 21 1 ∧ ¬ Active S 21 2)
    (hp : 0 < ‖u 1-u 2‖) :
    2*‖x 1‖ < ‖u 1-u 2‖ ∧ 2*‖x 2‖ < ‖u 1-u 2‖ := by
  have hc (t) : inner ℝ (row x t) (u 1-u 2) ≤ ‖u 1-u 2‖ := by
    have e : ‖row x t‖ ≤ 1 := maxSignedSum_le_iff.mp hl.cap _
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_of_le_one_left hp.le e)
  have test (i : Fin 7) (hi : ¬ Active S 21 i)
      (hw : ∀ t : Fin 64, t = 17 ∨ t = 19 ∨ t = 28 → Slack.word t i = Slack.word 21 i)
      (he : 2 * inner ℝ (u 1-u 2) (Slack.word 21 i • u i) = ‖u 1-u 2‖^2) :
      2*‖x i‖ < ‖u 1-u 2‖ := by
    let v := ‖x i‖ • (u 1-u 2) - ‖u 1-u 2‖ • (Slack.word 21 i • u i)
    have cut (t : Fin 64) (ht : t ∈ S) :=
      Thirteen.CrossPair.unit_cost hr.dirs hl.cap hl.exactMask ht (hl.pos i)
    have hs' := h.j_support hs hl ho hr v (by
      intro t ht ht'
      have hh := cut t ht
      rw [hw t ht'] at hh
      unfold v
      rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
      linarith only [mul_le_mul_of_nonneg_left (hc t) (hl.pos i).le,
        mul_le_mul_of_nonneg_left hh hp.le])
    have ht : inner ℝ (row x 21) v < 0 := by
      have hh := lt_of_le_of_ne (cut 21 hs.2.2.1)
        (fun hh => hi ((flip_iff hr.dirs hl.exactMask hs.2.2.1 (hl.pos i)).mpr hh.symm))
      unfold v
      rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
      linarith only [mul_le_mul_of_nonneg_left (hc 21) (hl.pos i).le,
        mul_lt_mul_of_pos_left hh hp]
    have hd := hs'.trans_lt (mul_neg_of_pos_of_neg (h.flow_prices_pos hr).2 ht)
    unfold v at hd
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hd
    apply lt_of_mul_lt_mul_right _ (sq_nonneg ‖u 1-u 2‖)
    linarith only [hd,congrArg (fun z : ℝ => ‖u 1-u 2‖*z) he]
  refine ⟨test 1 hn.1 (by decide +kernel) ?_,test 2 hn.2 (by decide +kernel) ?_⟩
  · rw [show Slack.word 21 1 = 1 by decide,one_smul,inner_sub_left,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm (u 2) (u 1),
      hr.dirs.unit,hr.dirs.unit]
    ring
  · rw [show Slack.word 21 2 = -1 by decide,
      show (-(1 : ℤˣ)) • u 2 = -u 2 by simp [Units.smul_def],inner_neg_right,
      inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,hr.dirs.unit,hr.dirs.unit]
    ring

theorem Ready.j_gradient (h : Ready x p true L M) (hu : Directions x u) :
    h.frame.left.cross * ‖u 1-u 2‖^2 = 2*h.frame.left.gain ∧
    h.frame.left.cross * inner ℝ (u 1-u 2) (x 0) =
      h.frame.a * h.frame.left.q * h.frame.left.cost := by
  have sc := scaled_difference (hu.along 1) (hu.along 2)
  constructor
  · change 2*‖x 1‖*‖x 2‖*‖u 1-u 2‖^2 =
      2*((‖x 1‖+‖x 2‖)^2-‖x 1+x 2‖^2)
    have hxy : inner ℝ (x 1) (x 2) = ‖x 1‖*(‖x 2‖*inner ℝ (u 1) (u 2)) := by
      rw [← real_inner_smul_right,← real_inner_smul_left,← hu.along,← hu.along]
    rw [norm_sub_sq_real,norm_add_sq_real,hxy,hu.unit,hu.unit]
    ring
  · have hel := congrArg (fun z : V => inner ℝ z (x 0)) sc
    change inner ℝ ((2*‖x 1‖*‖x 2‖) • (u 1-u 2)) (x 0) =
      inner ℝ ((‖x 1‖+‖x 2‖) • (x 1-x 2) + (‖x 2‖-‖x 1‖) • (x 1+x 2)) (x 0) at hel
    rw [real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      h.triL.yd,height_eq (x 1-x 2) (h.pos 0)] at hel
    change 2*‖x 1‖*‖x 2‖ * inner ℝ (u 1-u 2) (x 0) =
      ‖x 0‖*height (x 0) (x 1-x 2)*(‖x 1‖+‖x 2‖)
    linarith only [hel]

variable {z : ℝ}

def JWeight (e : Frame z) (μ : ℝ) : Prop :=
  ∃ r : ℝ, 2*e.left.α < r ∧ 2*e.left.β < r ∧ e.left.cross*r^2 = 2*e.left.gain ∧
    e.left.cross*((e.a+e.left.q)*r + μ*(e.marked.q+e.right.q)) ≤
      e.left.q*e.left.cost

theorem Ready.j_weight (h : Ready x p true L M) (hs : JRows S p)
    (hl : Live x S) (ho : normSum x = R 7)
    (hr : Reduced x u S 3 4 p 21 s ξ μ)
    (hn : ¬ Active S 21 1 ∧ ¬ Active S 21 2) : JWeight h.frame μ := by
  obtain ⟨hb,hc⟩ := h.j_gradient hr.dirs
  have hp : 0 < ‖u 1-u 2‖ := by
    apply norm_pos_iff.mpr
    intro hz
    rw [hz,norm_zero] at hb
    linarith only [hb,h.frame.left.positive h.frame.apos]
  obtain ⟨h₁,h₂⟩ := h.j_strict_norm hs hl ho hr hn hp
  refine ⟨_,h₁,h₂,hb,?_⟩
  have he := h.j_ball hs hl ho hr
  dsimp only at he
  rw [inner_sub_left,real_inner_smul_left,(h.j_heights hs).2.1] at he
  have hq : ‖row x 21‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [one_pow]
    exact hl.edge hs.2.2.1
  have tri : ‖u 1-u 2‖ ≤ ‖u 1-u 2 - μ • row x 21‖ + μ := by
    have t := norm_sub_le (u 1-u 2 - μ • row x 21) (-(μ • row x 21))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_smul,hq,
        Real.norm_of_nonneg (h.flow_prices_pos hr).2.le,mul_one] at t
    exact t
  have b := mul_pos h.frame.apos (add_pos h.frame.apos h.frame.left.qpos)
  have ht := mul_le_mul_of_nonneg_left tri b.le
  have he' : h.frame.a*((h.frame.a+h.frame.left.q)*‖u 1-u 2‖ +
      μ*(h.frame.marked.q+h.frame.right.q)) ≤ inner ℝ (u 1-u 2) (x 0) := by
    linarith only [he,ht]
  have c : 0 < h.frame.left.cross :=
    mul_pos (mul_pos (by norm_num) h.frame.left.αpos) h.frame.left.βpos
  apply le_of_mul_le_mul_left _ h.frame.apos
  linarith only [hc,mul_le_mul_of_nonneg_left he' c.le]

theorem JWeight.axial {e : Frame z} (hw : JWeight e μ) (hm : 0 < μ) :
    e.left.cross*(e.a+e.left.q) < e.left.q := by
  obtain ⟨r,h₁,h₂,_,ht⟩ := hw
  have hr : e.left.cost ≤ r := by unfold Pair.cost; linarith only [h₁,h₂]
  have hp : 0 < e.left.cross := mul_pos (mul_pos (by norm_num) e.left.αpos) e.left.βpos
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ e.left.cost from (add_pos e.left.αpos e.left.βpos).le)
  have hs := mul_pos hp (mul_pos hm (add_pos e.marked.qpos e.right.qpos))
  linarith only [hs,ht,mul_le_mul_of_nonneg_left hr (mul_pos hp (add_pos e.apos e.left.qpos)).le]

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
