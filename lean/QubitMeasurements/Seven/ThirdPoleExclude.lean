import QubitMeasurements.Seven.ThirdPolePrice

/-! K214816396311. Two strict filters and the remaining simultaneous conditions in both normalizations. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open SharedAxis (N D chord left right bridge pole depth reach coupling payment
  tailTrace sideTrace tailSum sum_split)

variable {w : Fin 11 → ℝ}

def reserve (x : Fin 7 → V3) :=
  ‖x 5‖^2 * coupling x * price x -
    edge x * (‖x 5‖^2 * coupling x + ‖x 0‖^2 * right x)

/-- All inequalities here are necessary. They are evaluated on the native tuple. -/
structure Residual (x : Fin 7 → V3) (w : Fin 11 → ℝ) : Prop where
  short : ‖x 1‖ < ‖x 0‖
  excess : 0 < surplus x w
  bid : 0 ≤ reserve x
  original : SixContacts.Bound x
  merged : SixContacts.Bound (merge x)
  margin : 0 < offset w
  component : 0 < w 7
  strict : cost x w * depth x < reach x * w 7
  axis : inner ℝ (x 0) (x 5) = 0
  obtuse : inner ℝ (x 4) (x 5) < 0
  projection : ∃ Q : ℝ, Q*‖x 6‖^2 = cost x w ^ 2 ∧
      reach x ^ 2 ≤ ‖chord x‖^2*(1-(sideTrace x + 2*offset w)-Q) ∧
      Q*‖x 0‖^2*‖chord x‖^2 < ‖x 0‖^2*‖chord x‖^2-depth x ^ 2

theorem Expansion.residual (h : Expansion x w) (ho : normSum x = R 7) : Residual x w := by
  have ht := h.shorter ho
  have hn : 191/100 ≤ normSum x := ho.symm ▸ SharedAxis.strict_floor.le
  exact ⟨ht,h.barrier ht hn,sub_nonneg.mpr (h.tangent ho),h.original,h.merged,
    h.axis_signs.2,h.component,h.minor,h.entries.g05,h.side,h.projections⟩

/-- The correction can be read directly from the tuple. -/
def gap (x : Fin 7 → V3) :=
  left x + right x + (‖x 0‖+‖x 1‖)*inner ℝ (x 4) (x 5) - price x

theorem Expansion.gap_eq (h : Expansion x w) : gap x = surplus x w := by
  rw [gap,price,h.entries.g45,surplus,offset]
  ring

def Pass (x : Fin 7 → V3) : Prop :=
  ‖x 1‖ < ‖x 0‖ ∧ 0 < gap x ∧ 0 ≤ reserve x

theorem Expansion.pass (h : Expansion x w) (ho : normSum x = R 7) : Pass x := by
  have hr := h.residual ho
  exact ⟨hr.short,h.gap_eq.symm ▸ hr.excess,hr.bid⟩

open Rectangle (normalize normalize_spec)

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem reduction108 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 214816396311)))
    (ho : normSum x = R 7) :
    ∃ w, Expansion (bring σ d x) w ∧ Residual (bring σ d x) w := by
  obtain ⟨w,h⟩ := expand108 σ d hc he
  exact ⟨w,h,h.residual ((identify108 σ d hc he).1.trans ho)⟩

theorem reduction108_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 214816396311)))
    (ho : normSum x / maxSignedSum x = R 7) :
    ∃ w, Expansion (bring σ d (normalize x)) w ∧ Residual (bring σ d (normalize x)) w := by
  obtain ⟨hc,ht,hl⟩ := normalize_spec hx he
  exact reduction108 σ d hc ht (hl.trans ho)

theorem filter108 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 214816396311)))
    (hf : ¬ Pass (bring σ d x)) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,hc,rfl⟩) fun ho => ?_
  obtain ⟨w,h⟩ := expand108 σ d hc he
  exact hf (h.pass ((identify108 σ d hc he).1.trans ho))

theorem filter108_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 214816396311)))
    (hf : ¬ Pass (bring σ d (normalize x))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := normalize_spec hx he
  exact hl.symm.trans_lt (filter108 σ d hc ht hf)

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
