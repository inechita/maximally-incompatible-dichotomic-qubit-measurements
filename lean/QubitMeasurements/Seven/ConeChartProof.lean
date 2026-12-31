import QubitMeasurements.Seven.ConeRecipe
import QubitMeasurements.Seven.ConeChamber

/-!
# Soundness of the minimum-pivot certificates
-/

namespace QubitSettings.Seven.Census.Cone

open Interpolation
open QubitSettings.Seven.Census.Positive (value)

namespace Chart

variable {n b : ℕ} (p : Chart n b)

noncomputable def points (a : Fin 11) : Fin n → Vec := fun i => vector a (p.weights i)

noncomputable def family (a : Fin 11) : Finset Vec := Finset.univ.image (p.points a)

noncomputable def coeff (d : Fin (b + 1)) (q : Vec) (i : Fin n) : ℝ :=
  q (p.pick d i) - if p.subtract i then q (p.pivot d) else 0

variable {p} {a : Fin 11} {m : ℕ}

theorem sample (p : Chart n b) (a : Fin 11) (i : Fin n) (k : Fin 22) :
    p.points a i (tope a k) = (value (p.weights i) k : ℝ) :=
  recover a (fun j => (value (p.weights i) j : ℝ)) k

theorem slot_real (a : Fin 11) (w : ℕ) (t : Word) :
    (slot a w t : ℝ) = 2048 + vector a w t := by
  rw [vector_eq]
  exact_mod_cast slot_eq a w t

theorem Good.distinguish (h : p.Good a m) (i j : Fin n) :
    0 < p.points a j (p.separator i j) ∧
    (i ≠ j → p.points a i (p.separator i j) = 0) := by
  obtain ⟨hp, hz⟩ := h.2.2.2.2 i j
  constructor
  · have he : (2048 : ℝ) < slot a (p.weights j) (p.separator i j) := by exact_mod_cast hp
    rw [slot_real] at he
    unfold points
    linarith only [he]
  · intro hn
    have he : (slot a (p.weights i) (p.separator i j) : ℝ) = 2048 := by exact_mod_cast hz hn
    rw [slot_real] at he
    unfold points
    linarith only [he]

theorem Good.injective (h : p.Good a m) : Function.Injective (p.points a) := by
  intro i j e
  by_contra hn
  obtain ⟨hp, hz⟩ := h.distinguish i j
  rw [← e, hz hn] at hp
  exact lt_irrefl _ hp

theorem Good.feasible (h : p.Good a m) (i : Fin n) :
    Feasible (sectionSpace a m) Finset.univ (p.points a i) := by
  refine ⟨section_iff.mpr ⟨?_, ?_⟩, fun t _ => vector_nonneg (h.1 i) t⟩
  · obtain ⟨G, hg⟩ := extend_form a (fun k => (value (p.weights i) k : ℝ))
    exact ⟨0, G, hg⟩
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := mem_retained.mp ht
    rw [sample, h.2.1 i k hk, Int.cast_zero]

theorem Good.sound (h : p.Good a m) :
    Sound (sectionSpace a m) Finset.univ (p.family a) := by
  intro u hu
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  refine ⟨h.feasible i, fun he => ?_⟩
  have hp := (h.distinguish i i).1
  rw [he] at hp
  exact lt_irrefl _ hp

theorem Good.pivot_exists (h : p.Good a m) {x : Vec} (hx : ∀ t, 0 ≤ x t) :
    ∃ d, ∀ i, 0 ≤ p.coeff d x i := by
  obtain ⟨d, _, hd⟩ := Finset.exists_min_image Finset.univ (fun d => x (p.pivot d))
    Finset.univ_nonempty
  refine ⟨d, fun i => sub_nonneg.mpr ?_⟩
  split
  · rename_i hi
    obtain ⟨j, he⟩ := h.2.2.1 d i hi
    rw [he]
    exact hd j (Finset.mem_univ _)
  · exact hx _

theorem linear_coeff (p : Chart n b) (d : Fin (b + 1)) {x : Vec}
    (hx : x ∈ sectionSpace a m) (i : Fin n) :
    p.coeff d x i = ∑ k, (p.linear a d i k : ℝ) * x (tope a k) := by
  have hs := (mem_section.mp hx).1
  cases hb : p.subtract i <;>
    simp only [coeff, linear, hb, Bool.false_eq_true, if_false, if_true, sub_zero,
      Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  · exact hs _
  · exact congrArg₂ (· - ·) (hs _) (hs _)

theorem Good.reconstruct (h : p.Good a m) (d : Fin (b + 1)) {x : Vec}
    (hx : x ∈ sectionSpace a m) :
    x = ∑ i, p.coeff d x i • p.points a i := by
  apply sub_eq_zero.mp
  refine chamber_separates a m _ ((sectionSpace a m).sub_mem hx
    ((sectionSpace a m).sum_mem (fun i _ => (sectionSpace a m).smul_mem _ (h.feasible i).1))) ?_
  intro t ht
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
  rw [Pi.sub_apply, sub_eq_zero, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, sample]
  have hz (j : Fin 22) (hj : m.testBit j.val = false) : x (tope a j) = 0 :=
    (mem_section.mp hx).2 _ (mem_retained.mpr ⟨j, hj, rfl⟩)
  cases hs : m.testBit s.val with
  | false => simp [hz s hs, fun i => h.2.1 i s hs]
  | true =>
    simp only [linear_coeff p d hx, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single s]
    · have hr : ∑ i, (p.linear a d i s : ℝ) * (value (p.weights i) s : ℝ) = 1 := by
        have hh := h.2.2.2.1 d s hs s hs
        rw [if_pos rfl] at hh
        exact_mod_cast hh
      simp only [mul_right_comm _ (x (tope a s)) _, ← Finset.sum_mul, hr, one_mul]
    · intro k _ hn
      cases hk : m.testBit k.val with
      | false => simp [hz k hk]
      | true =>
        have hr : ∑ i, (p.linear a d i k : ℝ) * (value (p.weights i) s : ℝ) = 0 := by
          have hh := h.2.2.2.1 d s hs k hk
          rw [if_neg hn] at hh
          exact_mod_cast hh
        simp only [mul_right_comm _ (x (tope a k)) _, ← Finset.sum_mul, hr, zero_mul]
    · simp

theorem Good.spans (h : p.Good a m) : Spans (sectionSpace a m) Finset.univ (p.family a) := by
  intro x hx
  obtain ⟨d, hd⟩ := h.pivot_exists (fun t => hx.2 t (Finset.mem_univ _))
  let c := Function.extend (p.points a) (p.coeff d x) (fun _ => (0 : ℝ))
  have he (i : Fin n) : c (p.points a i) = p.coeff d x i :=
    h.injective.extend_apply _ _ i
  refine ⟨c, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    rw [he]
    exact hd _
  · rw [family, Finset.sum_image h.injective.injOn]
    simp only [he]
    exact h.reconstruct d hx.1

theorem Good.covers (h : p.Good a m) : Covers (sectionSpace a m) Finset.univ (p.family a) := by
  intro x hx
  obtain ⟨c, hc, he⟩ := h.spans x hx.1
  obtain ⟨u, hu, hp⟩ := contributor hc he hx.2.1
  have hu' := h.sound u hu
  exact ⟨u, hu, hx.scale (complete a m).separates hu'.1 hu'.2
    (active_term h.sound hc he hu hp)⟩

theorem Good.rays (h : p.Good a m) (u : Vec) (hu : u ∈ p.family a) :
    Ray (sectionSpace a m) Finset.univ u := by
  apply (ray_iff_minimal (complete a m).separates h.sound h.covers hu).mpr
  intro v hv ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  by_cases hj : i = j
  · subst j; exact ha
  obtain ⟨hp, hz⟩ := h.distinguish i j
  exact (hp.ne' (ha _ (Finset.mem_univ _) (hz hj))).elim

theorem Good.card (h : p.Good a m) : (p.family a).card = n := by
  rw [family, Finset.card_image_of_injective _ h.injective]
  simp

theorem Good.strict (h : p.Good a m) {x : Vec}
    (hx : x ∈ sectionSpace a m) (he : Strict x (retained a m)) :
    ∃ c : Vec → ℝ, (∀ r ∈ p.family a, 0 < c r) ∧ x = ∑ r ∈ p.family a, c r • r :=
  strict_coefficients (fun r hr => (h.sound r hr).1)
    (fun r hr => (mem_section.mp (h.sound r hr).1.1).2) h.spans hx he

end Chart

end QubitSettings.Seven.Census.Cone
