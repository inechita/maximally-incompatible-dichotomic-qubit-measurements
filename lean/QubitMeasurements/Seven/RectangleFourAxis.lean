import QubitMeasurements.Seven.RectangleReadout

/-! A necessary root and an exact readout for actual tuples. The four axes are vector observables and do not include either exceptional length. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def coordinates (x : Fin 7 → V3) : Axes4 :=
  ⟨baseSq x,widthSq x,‖x 4‖^2 + inner ℝ (axis x) (x 4),inner ℝ (x 4) (x 5)⟩

theorem Input.axes_eq (h : Input x w) (l m : ℝ) :
    (projectState x w l m).axes4 = coordinates x := by
  have hm : widthSq x = ‖x 5‖^2+‖x 6‖^2+2*w 3 := by
    rw [widthSq,axis,norm_add_sq_real,h.gram.g56]
    ring
  rw [coordinates,hm,h.triad.ac,h.gram.g45]
  rfl

def Axes4.models (y : Axes4) (b L : ℝ) : Prop :=
  ∃ p, Admissible y.quartic p ∧ y.quartic.short p = b ∧ y.score p = L

theorem Input.models (h : Input x w) {l m : ℝ} (hb : Balance x l m) :
    (coordinates x).models ‖x 1‖ (normSum x) := by
  rw [← h.axes_eq l m,← project_score x w l m]
  exact ⟨_,(h.weak hb).readout h.rankData⟩

theorem Input.model_of_max (h : Input x w) (ho : normSum x = R 7) :
    (coordinates x).models ‖x 1‖ (R 7) := by
  obtain ⟨l,m,hb⟩ := h.balance ho
  rw [← ho]
  exact h.models hb

variable {y : Axes4}

theorem Axes4.no_third {b₁ b₂ b₃ L₁ L₂ L₃ : ℝ}
    (h₁ : y.models b₁ L₁) (h₂ : y.models b₂ L₂) (h₃ : y.models b₃ L₃)
    (hne : (b₁,L₁) ≠ (b₂,L₂)) :
    (b₃,L₃) = (b₁,L₁) ∨ (b₃,L₃) = (b₂,L₂) := by
  obtain ⟨u,hu,rfl,rfl⟩ := h₁
  obtain ⟨v,hv,rfl,rfl⟩ := h₂
  obtain ⟨p,hp,rfl,rfl⟩ := h₃
  have ht : u ≠ v := by
    intro e
    exact hne (by rw [e])
  rcases hu.no_third hv ht hp with e | e
  · exact .inl (by rw [e])
  · exact .inr (by rw [e])

/-- A sufficient strict comparison. A negative remainder cannot pass by squaring. -/
def Axes4.below (y : Axes4) (r : ℝ) : Prop :=
  0 ≤ r-y.remaining ∧ ∀ p, Admissible y.quartic p →
    y.quartic.scoreTest p (r-y.remaining) < 0

theorem Axes4.below_iff {r : ℝ} : y.below r ↔
    0 ≤ r-y.remaining ∧ ∀ p, Admissible y.quartic p → y.score p < r := by
  constructor
  · rintro ⟨h,ht⟩
    exact ⟨h,fun p hp => lt_sub_iff_add_lt.mp ((hp.test_lt h).mpr (ht p hp))⟩
  · rintro ⟨h,ht⟩
    exact ⟨h,fun p hp => (hp.test_lt h).mp (lt_sub_iff_add_lt.mpr (ht p hp))⟩

theorem Axes4.models_lt {b L r : ℝ} (h : y.models b L) (ht : y.below r) : L < r := by
  obtain ⟨p,hp,_,rfl⟩ := h
  exact (Axes4.below_iff.mp ht).2 p hp

theorem Input.below (h : Input x w) (ht : (coordinates x).below benchmark) :
    normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.cap,rfl⟩) fun ho => ?_
  exact benchmark_le_R.not_gt (Axes4.models_lt (h.model_of_max ho) ht)

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem quartic59 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611)))
    (ho : normSum x = R 7) :
    (coordinates (bring σ d x)).models ‖bring σ d x 1‖ (R 7) := by
  obtain ⟨hn,w,hw⟩ := identify59 σ d hc he
  exact hw.model_of_max (hn.trans ho)

theorem quartic59_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611)))
    (ho : normSum x / maxSignedSum x = R 7) :
    (coordinates (bring σ d (normalize x))).models ‖bring σ d (normalize x) 1‖ (R 7) := by
  obtain ⟨hn,w,hw⟩ := homogeneous59 σ d hx he
  exact hw.model_of_max (hn.trans ho)

theorem below59 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611)))
    (ht : (coordinates (bring σ d x)).below benchmark) : normSum x < R 7 := by
  obtain ⟨hn,w,hw⟩ := identify59 σ d hc he
  exact hn.symm.trans_lt (hw.below ht)

theorem below59_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611)))
    (ht : (coordinates (bring σ d (normalize x))).below benchmark) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hn,w,hw⟩ := homogeneous59 σ d hx he
  exact hn.symm.trans_lt (hw.below ht)

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
