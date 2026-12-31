import QubitMeasurements.Seven.ActiveRankSpan
import QubitMeasurements.Seven.CubeWinnerEndpoint

/-! Count antipodal pairs in the native first-positive encoding. The extra scalar detects a common derivative. Three further entries remove rotations, following Five/Count.lean. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.ContactRank

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → E}

open Slack (word)
open Transport (encode word_encode)
private abbrev V := EuclideanSpace ℝ (Fin 3)

noncomputable def contacts (x : Fin 7 → E) : Finset (Fin 64) :=
  Finset.univ.filter fun t => ‖∑ i, word t i • x i‖ = 1

theorem exact_contacts (x : Fin 7 → E) : Transport.Exact x (contacts x) := by
  intro t
  unfold contacts Slack.deficit
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), sub_eq_zero,eq_comm,sq_eq_one_iff]
  exact or_iff_left (by have hp := norm_nonneg (∑ i, word t i • x i); linarith)

theorem test_all_signs {x y : Fin 7 → V} {t : ℝ}
    (h : ∀ s : ↥(contacts x), ⟪∑ i, word s.val i • x i,
      ∑ i, word s.val i • y i⟫ = t)
    (ε : Fin 7 → ℤˣ) (hε : ‖∑ i, ε i • x i‖ = 1) :
    ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ = t := by
  have act (z : Fin 7 → V) : (∑ i, word (encode ε) i • z i) =
      (ε 0)⁻¹ • (∑ i, ε i • z i) := by
    simp only [word_encode, mul_smul, Finset.smul_sum]
  have ha : encode ε ∈ contacts x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [act,norm_units_zsmul,hε]⟩
  have hb := h ⟨encode ε,ha⟩
  change ⟪∑ i, word (encode ε) i • x i, ∑ i, word (encode ε) i • y i⟫ = t at hb
  rw [act,act] at hb
  rcases Int.units_eq_one_or ((ε 0)⁻¹) with h' | h' <;>
    rw [h'] at hb <;> simpa [Units.smul_def] using hb

private lemma zero_of_span {b : Fin 3 → V} (hs : Submodule.span ℝ (Set.range b) = ⊤)
    {z : V} (hz : ∀ i, ⟪b i, z⟫ = 0) : z = 0 := by
  have h (v : V) (hv : v ∈ Submodule.span ℝ (Set.range b)) : ⟪v, z⟫ = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨i, rfl⟩ := hv; exact hz i
    | zero => simp
    | add _ _ _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul _ _ _ hu => rw [real_inner_smul_left, hu, mul_zero]
  exact inner_self_eq_zero.mp (h z (by rw [hs]; trivial))

/-- For a motion with zero symmetric Gram derivative, three upper-triangular
entries on a spanning triple determine the motion. -/
private lemma zero_of_three {x y : Fin 7 → V} {p : Fin 3 → Fin 7}
    (hs : Submodule.span ℝ (Set.range (x ∘ p)) = ⊤)
    (h : ∀ i j, ⟪x i, y j⟫ + ⟪x j, y i⟫ = 0)
    (h01 : ⟪x (p 0), y (p 1)⟫ = 0) (h02 : ⟪x (p 0), y (p 2)⟫ = 0)
    (h12 : ⟪x (p 1), y (p 2)⟫ = 0) : y = 0 := by
  have hp (j : Fin 3) : y (p j) = 0 := by
    apply zero_of_span hs
    intro i
    change ⟪x (p i), y (p j)⟫ = 0
    have hij := h (p i) (p j)
    have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;> linarith
  funext j
  apply zero_of_span hs
  intro i
  simpa [hp i] using h (p i) j

/-- The seven length derivatives, contact derivatives plus a constant, and
three entries tested on a spanning triple. -/
noncomputable def contactTests (x : Fin 7 → EuclideanSpace ℝ (Fin 3)) (p : Fin 3 → Fin 7) :
    ((Fin 7 → EuclideanSpace ℝ (Fin 3)) × ℝ) →ₗ[ℝ]
      ((Fin 7 → ℝ) × (↥(contacts x) → ℝ) × ℝ × ℝ × ℝ) where
  toFun z := (fun i => ⟪x i, z.1 i⟫, fun s =>
    ⟪∑ i, word s.val i • x i, ∑ i, word s.val i • z.1 i⟫ + z.2,
    ⟪x (p 0), z.1 (p 1)⟫, ⟪x (p 0), z.1 (p 2)⟫, ⟪x (p 1), z.1 (p 2)⟫)
  map_add' y z := by
    ext <;> simp [smul_add, Finset.sum_add_distrib, inner_add_right]
    ring
  map_smul' r y := by
    have hs (s : Fin 64) : (∑ i, word s i • r • y.1 i) =
        r • ∑ i, word s i • y.1 i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    ext <;> simp [hs, real_inner_smul_right, mul_add]

/-- Formula for the contact component of the augmented map. -/
theorem contactTests_apply (x : Fin 7 → EuclideanSpace ℝ (Fin 3)) (p : Fin 3 → Fin 7)
    (z : (Fin 7 → EuclideanSpace ℝ (Fin 3)) × ℝ) (s : ↥(contacts x)) :
    (contactTests x p z).2.1 s =
      ⟪∑ i, word s.val i • x i, ∑ i, word s.val i • z.1 i⟫ + z.2 :=
  rfl

/-- The common scalar is zero by the absence of a uniform contact decrease.
Rigidity and the three extra equations then force the motion to vanish. -/
theorem contactTests_injective {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (hr : ∀ y : Fin 7 → EuclideanSpace ℝ (Fin 3), (∀ i, ⟪x i, y i⟫ = 0) →
      (∀ ε : Fin 7 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
        ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ = 0) →
      ∀ i j, ⟪x i, y j⟫ + ⟪x j, y i⟫ = 0)
    (hs : ∀ y : Fin 7 → EuclideanSpace ℝ (Fin 3), (∀ i, ⟪x i, y i⟫ = 0) →
      (∀ ε : Fin 7 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
        ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ = -1) → False) :
    ∃ p : Fin 3 → Fin 7, Function.Injective (contactTests x p) := by
  have hb := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range x)
  rw [hspan, finrank_top, finrank_euclideanSpace_fin] at hb
  obtain ⟨b, hb, htop, _⟩ := hb
  choose p hp using hb
  have hsp : Submodule.span ℝ (Set.range (x ∘ p)) = ⊤ := by
    rw [show x ∘ p = b from funext hp, htop]
  refine ⟨p, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨y, t⟩ hy
  have hd : ∀ i, ⟪x i, y i⟫ = 0 := fun i => congrFun (congrArg Prod.fst hy) i
  have hc := test_all_signs (x := x) (y := y) (t := -t) (fun s =>
    eq_neg_of_add_eq_zero_left (congrFun (congrArg (fun z => z.2.1) hy) s))
  have ht : t = 0 := by
    by_contra ht
    apply hs (t⁻¹ • y)
    · intro i
      simp [real_inner_smul_right, hd]
    · intro ε hε
      have he : (∑ i, ε i • (t⁻¹ • y) i) = t⁻¹ • ∑ i, ε i • y i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm (ε i) t⁻¹ (y i)
      rw [he, real_inner_smul_right, hc ε hε, mul_neg, inv_mul_cancel₀ ht]
  rw [ht, neg_zero] at hc
  exact Prod.ext (zero_of_three hsp (hr y hd hc) (congrArg (fun z => z.2.2.1) hy)
    (congrArg (fun z => z.2.2.2.1) hy) (congrArg (fun z => z.2.2.2.2) hy)) ht

/-- The augmented contact tests require at least eight antipodal contact pairs. -/
theorem twelve_of_tests {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} {p : Fin 3 → Fin 7}
    (hinj : Function.Injective (contactTests x p)) : 12 ≤ (contacts x).card := by
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_prod, Module.finrank_pi_fintype] at hd
  omega

theorem rigid_motion {x : Fin 7 → E} (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (hn : ∀ i, x i ≠ 0) (hx : Submodule.span ℝ (Set.range x) = ⊤)
    (ht : normSum x ^ 2 < 4) (he : ExtremeGram x)
    (y : Fin 7 → E) (hd : ∀ i, ⟪x i, y i⟫ = 0)
    (hc : ∀ ε : Fin 7 → ℤˣ, ‖∑ i, ε i • x i‖ = 1 →
      ⟪∑ i, ε i • x i, ∑ i, ε i • y i⟫ = 0) :
    ∀ i j, ⟪x i, y j⟫ + ⟪x j, y i⟫ = 0 := by
  obtain ⟨A, hA⟩ := motion_factors hf hl hn hx ht y hd (fun ε h => (hc ε h).le)
  simp only [hA] at hd hc ⊢
  refine row_motion he hf A hd fun ε h => ?_
  simpa only [Units.smul_def, map_sum, map_zsmul] using hc ε h

theorem twelve (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (he : ExtremeGram x) : 12 ≤ (contacts x).card := by
  have hn := nonzero_of_optimal hf hl
  have hs := full_span hf hl
  obtain ⟨p,hp⟩ := contactTests_injective hs
    (rigid_motion hf hl hn hs (square_lt_four hf) he) (no_uniform_decrease hf hl hn)
  exact twelve_of_tests hp

end QubitSettings.Seven.Census.ContactRank
