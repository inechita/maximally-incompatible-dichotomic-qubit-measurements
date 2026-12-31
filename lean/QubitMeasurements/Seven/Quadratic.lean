import QubitMeasurements.Seven.Slack

/-!
# Strict slack on a complete contact list

Maley, Appendix I (original Proposition 4.1). A signed integer dependence
between the quadratic rows can force an unlisted contact. We check the
dependence directly, without assuming interpolation or positive semidefiniteness.
-/

namespace QubitSettings.Seven.Census

open Slack (word deficit)

local notation "W" => Fin 64
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- A strict slack assignment vanishes exactly on the proposed list. -/
def Strict (q : W → ℝ) (A : Finset W) : Prop :=
  ∀ t, 0 ≤ q t ∧ (q t = 0 ↔ t ∈ A)

def feature (t : W) (i j : Fin 7) : ℤ := (word t i : ℤ) * (word t j : ℤ)

/-- Allow an arbitrary constant and nonsymmetric coefficients. -/
noncomputable def form (c : ℝ) (G : Fin 7 → Fin 7 → ℝ) (t : W) :=
  c - ∑ i, ∑ j, (feature t i j : ℝ) * G i j

theorem deficit_form (x : Fin 7 → V) :
    deficit x = form 1 (fun i j => inner ℝ (x i) (x j)) := by
  funext t
  simp only [deficit, form, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right,
    feature, Int.cast_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (x j) (x i)]
  ring

theorem strict_of_cap {x : Fin 7 → V} {A : Finset W} (hc : maxSignedSum x ≤ 1)
    (he : ∀ t, deficit x t = 0 ↔ t ∈ A) : Strict (deficit x) A := by
  intro t
  refine ⟨?_, he t⟩
  have h := maxSignedSum_le_iff.mp hc (word t)
  unfold deficit
  nlinarith [norm_nonneg (∑ i, word t i • x i)]

/-- A pair (t,n) means n+1 copies of t, hence positive multiplicity. -/
abbrev Side := List (Fin 64 × ℕ)

def mass : Side → ℕ
  | [] => 0
  | (_,n) :: l => (n + 1) + mass l

def coeff (i j : Fin 7) : Side → ℤ
  | [] => 0
  | (t,n) :: l => ((n : ℤ) + 1) * feature t i j + coeff i j l

noncomputable def total (q : W → ℝ) : Side → ℝ
  | [] => 0
  | (t,n) :: l => ((n : ℝ) + 1) * q t + total q l

theorem total_form (c : ℝ) (G : Fin 7 → Fin 7 → ℝ) (l : Side) :
    total (form c G) l =
      (mass l : ℝ) * c - ∑ i, ∑ j, (coeff i j l : ℝ) * G i j := by
  induction l with
  | nil => simp [total, mass, coeff]
  | cons a l ih =>
    obtain ⟨t,n⟩ := a
    rw [total, ih]
    simp only [form, mass, coeff, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_one, add_mul, Finset.sum_add_distrib, mul_sub,
      Finset.mul_sum, mul_assoc]
    ring

theorem total_nonneg {q : W → ℝ} (h : ∀ t, 0 ≤ q t) (l : Side) : 0 ≤ total q l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    obtain ⟨t,n⟩ := a
    exact add_nonneg (mul_nonneg (by positivity) (h t)) ih

theorem total_zero_iff {q : W → ℝ} {A : Finset W} (h : Strict q A) (l : Side) :
    total q l = 0 ↔ ∀ p ∈ l, p.1 ∈ A := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    obtain ⟨t,n⟩ := a
    have hp : 0 < (n : ℝ) + 1 := by positivity
    rw [total, add_eq_zero_iff_of_nonneg (mul_nonneg hp.le (h t).1)
      (total_nonneg (fun i => (h i).1) l), mul_eq_zero, ih, (h t).2]
    simp [hp.ne']

def Balance (l r : Side) : Prop :=
  mass l = mass r ∧ ∀ i j, coeff i j l = coeff i j r

instance (l r : Side) : Decidable (Balance l r) := by unfold Balance; infer_instance

theorem Balance.eq {l r : Side} (h : Balance l r) (c : ℝ) (G : Fin 7 → Fin 7 → ℝ) :
    total (form c G) l = total (form c G) r := by
  simp only [total_form, h.1, h.2]

/-- The all-real strict test. Every unlisted word must have positive slack. -/
def Excluded (A : Finset W) : Prop :=
  ∀ c G, ¬ Strict (form c G) A

theorem Balance.exclude {l r : Side} {A : Finset W} (h : Balance l r)
    (hr : ∀ p ∈ r, p.1 ∈ A) (hl : ¬ ∀ p ∈ l, p.1 ∈ A) : Excluded A := by
  intro c G hs
  exact hl ((total_zero_iff hs l).mp ((h.eq c G).trans ((total_zero_iff hs r).mpr hr)))

theorem Excluded.no_vectors {A : Finset W} (h : Excluded A) {x : Fin 7 → V}
    (hc : maxSignedSum x ≤ 1) : ¬ (∀ t, deficit x t = 0 ↔ t ∈ A) := by
  intro he
  have hs := strict_of_cap hc he
  rw [deficit_form] at hs
  exact h _ _ hs

/-- Each balance is checked once, irrespective of how many masks it excludes. -/
structure Trade where
  left : Side
  right : Side
  balanced : Balance left right

def Trade.fits (b : Trade) (a : List W) : Bool :=
  b.right.all (fun p => a.contains p.1) && !(b.left.all (fun p => a.contains p.1))

theorem Trade.sound {b : Trade} {a : List W} (h : b.fits a = true) :
    Excluded a.toFinset := by
  have hh : (∀ p ∈ b.right, p.1 ∈ a) ∧ ¬ (∀ p ∈ b.left, p.1 ∈ a) := by
    unfold Trade.fits at h
    obtain ⟨hr, hl⟩ := Bool.and_eq_true _ _ |>.mp h
    refine ⟨?_, ?_⟩
    · simpa [List.all_eq_true] using hr
    · intro ht
      have hh : b.left.all (fun p => a.contains p.1) = true := by
        simpa [List.all_eq_true] using ht
      rw [hh] at hl
      contradiction
  exact b.balanced.exclude (by simpa only [List.mem_toFinset] using hh.1)
    (by simpa only [List.mem_toFinset] using hh.2)

end QubitSettings.Seven.Census
