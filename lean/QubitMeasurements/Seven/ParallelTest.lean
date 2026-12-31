import QubitMeasurements.Seven.ParallelIndependence
import QubitMeasurements.Seven.MinorBlend

/-!
# Parallelism certificates

Each of the two combinations pairs to zero with both columns of an
independent pair. The three remaining pairings have a negative product,
contrary to the mixed determinant identity in dimension three.
-/

namespace QubitSettings.Seven.Census.Parallel

open Minor
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def unit (i : Fin 7) : Combination := fun j => if j = i then 1 else 0

theorem blend_unit (x : Fin 7 → V3) (i : Fin 7) : blend x (unit i) = x i := by
  simp [unit, blend, ite_smul]

structure Test where
  a : Fin 7
  b : Fin 7
  u : Combination
  v : Combination
  p : Fin 7
  uv : ℤ
  up : ℤ
  vp : ℤ

variable {n : ℕ}

def Test.Valid (s : Test) (D : Directions n) : Prop :=
  s.a ≠ s.b ∧
  Vanishes D (unit s.a) s.u ∧ Vanishes D (unit s.a) s.v ∧
  Vanishes D (unit s.b) s.u ∧ Vanishes D (unit s.b) s.v ∧
  StrictSign D s.u s.v s.uv ∧ StrictSign D s.u (unit s.p) s.up ∧
  StrictSign D s.v (unit s.p) s.vp ∧ s.uv * s.up * s.vp = -1

instance (s : Test) (D : Directions n) : Decidable (s.Valid D) := by
  unfold Test.Valid
  infer_instance

theorem negative {a b c : ℝ} {r s t : ℤ}
    (ha : 0 < (r : ℝ) * a) (hb : 0 < (s : ℝ) * b) (hc : 0 < (t : ℝ) * c)
    (he : r * s * t = -1) : a * b * c < 0 := by
  have h : (r : ℝ) * s * t = -1 := by exact_mod_cast he
  have hp := mul_pos (mul_pos ha hb) hc
  rw [show (r : ℝ) * a * (s * b) * (t * c) = (r : ℝ) * s * t * (a * b * c) by ring, h] at hp
  simpa using hp

theorem Test.Valid.exclude {s : Test} {D : Directions n} (h : s.Valid D)
    {x : Fin 7 → V3} {c : Fin n → ℝ} {L : List (Fin 64)}
    (hs : Separates L) (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x L.toFinset)
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hp : ∀ i, 0 < c i) : False := by
  obtain ⟨hab, hau, hav, hbu, hbv, huv, hup, hvp, hneg⟩ := h
  have hn := negative (huv.sign hg hp) (hup.sign hg hp) (hvp.sign hg hp) hneg
  apply hn.not_ge
  have ha := hs.area_ne hc he hab
  apply parallel_sign ha
  · simpa only [blend_unit] using hau.inner_eq hg
  · simpa only [blend_unit] using hav.inner_eq hg
  · simpa only [blend_unit] using hbu.inner_eq hg
  · simpa only [blend_unit] using hbv.inner_eq hg

end QubitSettings.Seven.Census.Parallel
