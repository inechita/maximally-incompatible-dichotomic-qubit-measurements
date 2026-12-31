import QubitMeasurements.Seven.ParallelTest

/-!
# Shared perpendiculars with an overlapping probe

Only the two signs involving the probe may use its unknown Gram diagonal.
Remove that coordinate for the strict ray test, then put back a term
whose oriented coefficient is nonnegative. A zero diagonal is allowed.
-/

namespace QubitSettings.Seven.Census.Parallel

open Minor
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def offProbe (f : Combination) (p : Fin 7) : Combination :=
  fun i => if i = p then 0 else f i

theorem blend_split (x : Fin 7 → V3) (f : Combination) (p : Fin 7) :
    blend x f = blend x (offProbe f p) + (f p : ℝ) • x p := by
  have h (i : Fin 7) : (f i : ℝ) • x i =
      (offProbe f p i : ℝ) • x i + if i = p then (f p : ℝ) • x p else 0 := by
    by_cases hi : i = p <;> simp [offProbe, hi]
  unfold blend
  exact (Finset.sum_congr rfl (fun i _ => h i)).trans (by simp [Finset.sum_add_distrib])

variable {n : ℕ}

def ProbeSign (D : Directions n) (f : Combination) (p : Fin 7) (s : ℤ) : Prop :=
  0 ≤ s * f p ∧ StrictSign D (offProbe f p) (unit p) s

instance (D : Directions n) (f : Combination) (p : Fin 7) (s : ℤ) :
    Decidable (ProbeSign D f p s) := by
  unfold ProbeSign
  infer_instance

theorem ProbeSign.sign {D : Directions n} {f : Combination} {p : Fin 7} {s : ℤ}
    (h : ProbeSign D f p s) {x : Fin 7 → V3} {c : Fin n → ℝ}
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hp : ∀ i, 0 < c i) :
    0 < (s : ℝ) * inner ℝ (blend x f) (x p) := by
  have ht := h.2.sign hg hp
  rw [blend_unit] at ht
  rw [blend_split x f p, inner_add_left, real_inner_smul_left, mul_add, ← mul_assoc,
    real_inner_self_eq_norm_sq]
  exact add_pos_of_pos_of_nonneg ht (mul_nonneg (by exact_mod_cast h.1) (sq_nonneg _))

/-- Orthogonality and the mutual sign still require disjoint support.
The probe may overlap either combination, with the indicated sign. -/
def Test.WithProbe (s : Test) (D : Directions n) : Prop :=
  s.a ≠ s.b ∧
  Vanishes D (unit s.a) s.u ∧ Vanishes D (unit s.a) s.v ∧
  Vanishes D (unit s.b) s.u ∧ Vanishes D (unit s.b) s.v ∧
  StrictSign D s.u s.v s.uv ∧ ProbeSign D s.u s.p s.up ∧
  ProbeSign D s.v s.p s.vp ∧ s.uv * s.up * s.vp = -1

instance (s : Test) (D : Directions n) : Decidable (s.WithProbe D) := by
  unfold Test.WithProbe
  infer_instance

theorem Test.WithProbe.exclude {s : Test} {D : Directions n} (h : s.WithProbe D)
    {x : Fin 7 → V3} {c : Fin n → ℝ} {L : List (Fin 64)}
    (hs : Separates L) (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x L.toFinset)
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hp : ∀ i, 0 < c i) : False := by
  obtain ⟨hab, hau, hav, hbu, hbv, huv, hup, hvp, hneg⟩ := h
  have hn := negative (huv.sign hg hp) (hup.sign hg hp) (hvp.sign hg hp) hneg
  apply hn.not_ge
  apply parallel_sign (hs.area_ne hc he hab)
  · simpa only [blend_unit] using hau.inner_eq hg
  · simpa only [blend_unit] using hav.inner_eq hg
  · simpa only [blend_unit] using hbu.inner_eq hg
  · simpa only [blend_unit] using hbv.inner_eq hg

end QubitSettings.Seven.Census.Parallel
