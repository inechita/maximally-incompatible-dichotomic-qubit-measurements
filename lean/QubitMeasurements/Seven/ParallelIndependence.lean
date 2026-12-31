import QubitMeasurements.Seven.ParallelRank
import QubitMeasurements.Seven.ParallelContact

/-!
# Pair independence from exact contact signs

A missing single flip certifies that the flipped column is nonzero.
At any contact the signed projections of the nonzero columns on its
sum are strictly positive. Two proportional columns would therefore
have the same relative sign at every contact.
-/

namespace QubitSettings.Seven.Census.Parallel

open Slack (word)
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def flip (i : Fin 7) (t : Fin 64) : Fin 64 :=
  Transport.perm (Equiv.refl _) (fun j => if j = i then -1 else 1) t

def Separates (L : List (Fin 64)) : Prop :=
  (∀ i : Fin 7, ∃ t ∈ L, flip i t ∉ L) ∧
    ∀ i j : Fin 7, i ≠ j →
      (∃ t ∈ L, word t j = word t i) ∧ (∃ t ∈ L, word t j = -word t i)

instance (L : List (Fin 64)) : Decidable (Separates L) := by
  unfold Separates
  infer_instance

variable {x : Fin 7 → V3} {L : List (Fin 64)}

theorem nonzero_of_flip {i : Fin 7} {t : Fin 64} (he : Transport.Exact x L.toFinset)
    (ht : t ∈ L) (hm : flip i t ∉ L) : x i ≠ 0 := by
  intro hx
  have hf : Slack.deficit x t = Slack.deficit x (flip i t) := by
    apply Transport.deficit_eq (O := LinearIsometryEquiv.refl ℝ V3) (σ := Equiv.refl _)
      (d := fun j => if j = i then -1 else 1)
    intro j
    by_cases h : j = i
    · simp [h, hx]
    · simp [h]
  apply hm
  rw [← List.mem_toFinset, ← he, ← hf, he, List.mem_toFinset]
  exact ht

theorem Separates.nonzero (h : Separates L) (he : Transport.Exact x L.toFinset)
    (i : Fin 7) : x i ≠ 0 := by
  obtain ⟨t, ht, hm⟩ := h.1 i
  exact nonzero_of_flip he ht hm

theorem Separates.area_ne (h : Separates L) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x L.toFinset) {i j : Fin 7} (hij : i ≠ j) :
    area (x i) (x j) ≠ 0 := by
  intro hz
  have pos (t) (ht : t ∈ L) (k : Fin 7) :
      0 < ((word t k : ℤ) : ℝ) * inner ℝ (x k) (probe x t) :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr (h.nonzero he k)) _)
      (orient hc ((he t).mpr (List.mem_toFinset.mpr ht)) k)
  have aa : 0 < inner ℝ (x i) (x i) := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr (h.nonzero he i)) _
  have rel (t) (r : ℝ) :
      inner ℝ (x i) (x i) * (r * inner ℝ (x j) (probe x t)) =
        inner ℝ (x i) (x j) * (r * inner ℝ (x i) (probe x t)) := by
    have e := congrArg (fun z => inner ℝ z (probe x t)) (collapse hz)
    simp only [real_inner_smul_left] at e
    linear_combination r * e
  obtain ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩ := h.2 i j hij
  have s := pos u hu j
  rw [eu] at s
  have hs := mul_pos aa s
  rw [rel] at hs
  have hab := pos_of_mul_pos_left hs (pos u hu i).le
  have f := pos v hv j
  rw [ev, Units.val_neg, Int.cast_neg, neg_mul, neg_pos] at f
  have hf := mul_neg_of_pos_of_neg aa f
  rw [rel] at hf
  exact (mul_pos hab (pos v hv i)).not_ge hf.le

theorem Separates.independent (h : Separates L) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x L.toFinset) {i j : Fin 7} (hij : i ≠ j) :
    LinearIndependent ℝ ![x i, x j] :=
  Parallel.independent (h.area_ne hc he hij)

end QubitSettings.Seven.Census.Parallel
