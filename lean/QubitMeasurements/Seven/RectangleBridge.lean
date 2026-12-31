import QubitMeasurements.Seven.RectangleShape

/-! All three scalar predicates are necessary at equality. The rank conditions follow on the entire exact mask. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {l m : ℝ}

theorem Input.weak (h : Input x w) (hb : Balance x l m) :
    Weak (projectState x w l m) := by
  obtain ⟨hk,h3,h4,h5,h6,h7⟩ := h.positive
  obtain ⟨hl,ha,_,_,he⟩ := h.separation hb
  obtain ⟨hn,hd,hg⟩ := h.price_system hb
  obtain ⟨hp,hr,hq⟩ := h.prices hb
  rw [add_assoc (‖x 2‖^2)] at hq
  have hh := h.length_equation hb
  rw [h.hinge_sq] at hn hd hh
  exact ⟨h.pos,⟨hk,h3,h4,h5,h6,h7,h.alpha_pos⟩,
    ⟨h.nondegenerate.2.1,ha,h.d_sq,sq_nonneg _,sq_nonneg _,sq_nonneg _,sq_nonneg _,
      sq_nonneg (gap x)⟩,
    ⟨hb.positive,hb.order,hl,he⟩,h.singleton.1,h.singleton.2,h.radial_left,h.radial_right,
    hn,hd,hg,hr,hp,hq,h.second_tag hb,hh⟩

theorem project_score (x : Fin 7 → V3) (w : Fin 10 → ℝ) (l m : ℝ) :
    (projectState x w l m).score = normSum x := by
  simp [State.score,State.f,State.remaining,projectState,baseSq,normSum,
    Fin.sum_univ_succ,Real.sqrt_sq (norm_nonneg _),add_assoc]

theorem project_allow (x : Fin 7 → V3) (w : Fin 10 → ℝ) (l m : ℝ) :
    (projectState x w l m).allow = Twin.allowance (merge x) := by
  simp [State.allow,State.remaining,projectState,baseSq,gap,Twin.allowance,merge,normSum,
    Fin.sum_univ_succ,Real.sqrt_sq (norm_nonneg _),add_assoc]

theorem Input.budget (h : Input x w) (ho : normSum x = R 7) :
    Budget (projectState x w l m) := by
  constructor
  · change 12987/12500 * Real.sqrt (gap x^2) < pairSum x
    rw [Real.sqrt_sq (show 0 ≤ gap x from norm_nonneg _)]
    exact (h.residual ho).high
  · rw [project_score,ho]
    exact benchmark_le_R
  · rw [project_score]
    have hh := h.full
    simp [Twin.allowance,Fin.sum_univ_succ] at hh
    simp only [projectState,baseSq]
    linarith only [hh]
  · rw [project_allow]
    exact h.compensation

theorem Input.rankData (h : Input x w) :
    RankData (projectState x w l m) := by
  have hm : (projectState x w l m).M = widthSq x := by
    rw [widthSq,axis,norm_add_sq_real,h.gram.g56]
    simp only [State.M,projectState]
    ring
  have hj : (projectState x w l m).J = poleSq x := by
    rw [State.J,hm]
    change 1-baseSq x-widthSq x = poleSq x
    linarith only [h.triad_unit]
  have ht : (projectState x w l m).eval = test x w := by
    unfold State.eval State.offset State.rate
    rw [hj,hm]
    rfl
  constructor
  · rw [hj,hm]
    exact ⟨h.axis_pos,h.pole_pos,h.arm_gt,h.arm_lt⟩
  · rw [hj,hm]
    exact h.radial_circle
  · rw [hm]
    exact h.split_sq
  · rw [hj,hm]
    exact h.radial_swing
  · rw [hj,hm]
    exact h.swing_sq
  · rw [hj]
    exact h.last_sq
  · rw [ht]
    exact h.root_eq
  · rw [ht]
    exact fun _ hz => h.compare hz

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
