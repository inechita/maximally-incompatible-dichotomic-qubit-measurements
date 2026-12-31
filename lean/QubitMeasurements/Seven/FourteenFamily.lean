import QubitMeasurements.Seven.FourteenRay
import QubitMeasurements.Seven.ConeCoverage

/-!
# From shared slack rays to a full family for one chamber

A spanning list is certified by its feasible points and a separating
word for each ordered pair. This gives all extreme directions without
reducing the recursive clipping computation for each chamber.
-/

namespace QubitSettings.Seven.Census.Fourteen

open Cone Interpolation

structure Family (n : ℕ) (a : Fin 11) (m : ℕ) where
  slack : Fin n → ℕ
  codes : Fin n → ℕ
  fits : ∀ i, Fits (slack i) (codes i)
  feasible : ∀ i, Feasible (sectionSpace a m) Finset.univ (point (slack i))
  sep : ∀ i j, ∃ t, 0 < point (slack j) t ∧ (i ≠ j → point (slack i) t = 0)
  spans : Spans (sectionSpace a m) Finset.univ (Finset.univ.image (fun i => point (slack i)))

namespace Family

variable {n : ℕ} {a : Fin 11} {m : ℕ} (f : Family n a m)

noncomputable def points : Fin n → Vec := fun i => point (f.slack i)

noncomputable def family : Finset Vec := Finset.univ.image f.points

theorem distinct {i j : Fin n} (h : i ≠ j) (c : ℝ) : f.points j ≠ c • f.points i := by
  intro eq
  obtain ⟨t, hp, hz⟩ := f.sep i j
  change 0 < f.points j t at hp
  rw [eq, Pi.smul_apply, points, hz h, smul_zero] at hp
  exact lt_irrefl _ hp

theorem injective : Function.Injective f.points := by
  intro i j eq
  by_contra h
  exact f.distinct h 1 (by rw [one_smul, eq])

theorem sound : Sound (sectionSpace a m) Finset.univ f.family := by
  intro u hu
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  refine ⟨f.feasible i, fun he => ?_⟩
  obtain ⟨t, hp, _⟩ := f.sep i i
  change 0 < f.points i t at hp
  rw [he] at hp
  exact lt_irrefl _ hp

theorem covers : Covers (sectionSpace a m) Finset.univ f.family := by
  intro x hx
  obtain ⟨c, hc, he⟩ := f.spans x hx.1
  obtain ⟨u, hu, hp⟩ := contributor hc he hx.2.1
  have hu' := f.sound u hu
  exact ⟨u, hu, hx.scale (complete a m).separates hu'.1 hu'.2
    (active_term f.sound hc he hu hp)⟩

theorem rays (u : Vec) (hu : u ∈ f.family) : Ray (sectionSpace a m) Finset.univ u := by
  apply (ray_iff_minimal (complete a m).separates f.sound f.covers hu).mpr
  intro v hv ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  by_cases hj : i = j
  · subst j
    exact ha
  obtain ⟨t, hp, hz⟩ := f.sep i j
  exact (hp.ne' (ha t (Finset.mem_univ _) (hz hj))).elim

theorem card : f.family.card = n := by
  rw [family, Finset.card_image_of_injective _ f.injective]
  simp

theorem extreme {x : Vec} :
    Extreme (sectionSpace a m) Finset.univ x ↔
      ∃ r ∈ f.family, ∃ c : ℝ, 0 < c ∧ x = c • r := by
  have hd := (complete a m).separates
  rw [← ray_iff_extreme hd]
  refine ⟨f.covers x, ?_⟩
  rintro ⟨r, hr, c, hc, rfl⟩
  have h := f.rays r hr
  refine h.transfer hd
    ⟨(sectionSpace a m).smul_mem c h.1.1, fun j hj => mul_nonneg hc.le (h.1.2 j hj)⟩
    (smul_ne_zero hc.ne' h.2.1) ?_
  intro j _ hj
  rw [Pi.smul_apply, hj, smul_zero]

theorem agrees (x : Vec) :
    (∃ r ∈ f.family, ∃ c : ℝ, 0 < c ∧ x = c • r) ↔
    ∃ r ∈ Cone.rays a m, ∃ c : ℝ, 0 < c ∧ x = c • liftZ r := by
  rw [← f.extreme, extreme_iff]

theorem strict {x : Vec} (hx : x ∈ sectionSpace a m) (he : Strict x (retained a m)) :
    ∃ c : Vec → ℝ, (∀ r ∈ f.family, 0 < c r) ∧ x = ∑ r ∈ f.family, c r • r :=
  strict_coefficients (fun r hr => (f.sound r hr).1)
    (fun r hr => (mem_section.mp (f.sound r hr).1.1).2) f.spans hx he

/-- A single positive coefficient vector gives all the deficits, all
off-diagonal Gram entries and the trace of the same capped tuple. -/
theorem gram {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (retained a m)) :
    ∃ c : Vec → ℝ, (∀ r ∈ f.family, 0 < c r) ∧ GramExpansion x f.family c := by
  have hm : Slack.deficit x ∈ sectionSpace a m :=
    mem_section.mpr ⟨interpolate_deficit _ _, fun t ht => (he t).mpr ht⟩
  obtain ⟨c, h, eq⟩ := f.strict hm (strict_of_cap hc he)
  exact ⟨c, h, gram_expansion eq⟩

end Family

end QubitSettings.Seven.Census.Fourteen
