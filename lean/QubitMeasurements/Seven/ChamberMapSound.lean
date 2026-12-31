import QubitMeasurements.Seven.ChamberMapFixtures

/-! Every strict probe in a realization with a listed orientation belongs to the original table. The same placement works for the entire set, including any ties. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

open Transport (mask)

def Covered (S : Finset (Fin 64)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (a : Fin 11),
    mask σ d S ⊆ (template a).toFinset

theorem membership {x : Cols} {a : Fin 11} {S : Finset (Fin 64)}
    (hx : Fits x (chi a)) (hs : Holds x S) : S ⊆ (template a).toFinset := by
  intro t ht
  rcases table_complete a t with h | h
  · exact List.mem_toFinset.mpr h
  · exact (excludes_word hx hs h ht).elim

theorem covered_of_mask {S : Finset (Fin 64)} {σ : Equiv.Perm (Fin 7)} {d : Fin 7 → ℤˣ}
    (h : Covered (mask σ d S)) : Covered S := by
  obtain ⟨τ,e,a,ha⟩ := h
  rw [mask_comp] at ha
  exact ⟨_,_,a,ha⟩

def alt (f : Signs) (i j k : Fin 7) : ℤ :=
  if i < j then
    if j < k then f i j k else if i < k then -f i k j else f k i j
  else
    if i < k then -f j i k else if j < k then f j k i else -f k j i

theorem Fits.distinct {x : Cols} {f : Signs} (hx : Fits x f)
    {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < (alt f i j k : ℝ) * det (x i) (x j) (x k) := by
  unfold alt
  split_ifs
  · exact hx i j k (by omega) (by omega)
  · rw [Int.cast_neg,det_swap (x i) (x k) (x j),neg_mul_neg]
    exact hx i k j (by omega) (by omega)
  · rw [← det_cycle (x i) (x j) (x k)]
    exact hx k i j (by omega) (by omega)
  · rw [Int.cast_neg,det_first (x j) (x i) (x k),neg_mul_neg]
    exact hx j i k (by omega) (by omega)
  · rw [det_cycle (x j) (x k) (x i)]
    exact hx j k i (by omega) (by omega)
  · rw [Int.cast_neg,det_cycle (x j) (x k) (x i),det_first (x k) (x j) (x i),neg_mul_neg]
    exact hx k j i (by omega) (by omega)

end QubitSettings.Seven.Census.Arrangement
