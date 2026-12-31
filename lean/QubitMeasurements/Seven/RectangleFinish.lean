import QubitMeasurements.Seven.RectangleFiber

/-! Signed score and homogeneous ratio on a closed region, and necessary scalar conditions on every remaining optimizer. No converse or exhaustion is asserted. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def Survives (s : State) : Prop :=
  Weak s ∧ Budget s ∧ RankData s ∧
    (s.q < 1/10 ∨ 121/500 < s.M ∨ 1347/1000 < s.f+Real.sqrt s.q+Real.sqrt s.E+Real.sqrt s.C)

theorem Input.outside (h : Input x w) (ho : normSum x = R 7) :
    baseSq x < 1/10 ∨ 121/500 < widthSq x ∨ 1347/1000 < firstFive x := by
  by_contra! hh
  exact (h.in_region hh).not_ge (benchmark_le_R.trans_eq ho.symm)

theorem Input.project_survives (h : Input x w) (ho : normSum x = R 7) {l m : ℝ}
    (hb : Balance x l m) :
    Survives (projectState x w l m) ∧ (projectState x w l m).score = R 7 := by
  refine ⟨⟨h.weak hb,h.budget ho,h.rankData,?_⟩,(project_score x w l m).trans ho⟩
  have hh := h.outside ho
  simp only [projectState,State.M,State.f,baseSq,Real.sqrt_sq (norm_nonneg _)]
  have he : widthSq x = ‖x 5‖^2 + ‖x 6‖^2 + 2*w 3 := by
    rw [widthSq,axis,norm_add_sq_real,h.gram.g56]
    ring
  rw [he] at hh
  exact hh

theorem Input.survives (h : Input x w) (ho : normSum x = R 7) :
    ∃ s : State, Survives s ∧ s.score = R 7 := by
  obtain ⟨l,m,hb⟩ := h.balance ho
  exact ⟨_,h.project_survives ho hb⟩

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem region59 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611)))
    (hr : Region (bring σ d x)) : normSum x < benchmark ∧ normSum x < R 7 := by
  obtain ⟨hn,w,hw⟩ := identify59 σ d hc he
  have ht := hn.symm.trans_lt (hw.in_region hr)
  exact ⟨ht,ht.trans_le benchmark_le_R⟩

theorem region_ratio59 (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611)))
    (hr : Region (bring σ d (normalize x))) :
    normSum x / maxSignedSum x < benchmark ∧ normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hn,w,hw⟩ := homogeneous59 σ d hx he
  have ht := hn.symm.trans_lt (hw.in_region hr)
  exact ⟨ht,ht.trans_le benchmark_le_R⟩

theorem scalar59 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611)))
    (ho : normSum x = R 7) :
    ∃ s : State, Survives s ∧ s.score = R 7 := by
  obtain ⟨hn,w,hw⟩ := identify59 σ d hc he
  exact hw.survives (hn.trans ho)

theorem scalar_ratio59 (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611)))
    (ho : normSum x / maxSignedSum x = R 7) :
    ∃ s : State, Survives s ∧ s.score = R 7 := by
  obtain ⟨hn,w,hw⟩ := homogeneous59 σ d hx he
  exact hw.survives (hn.trans ho)

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
