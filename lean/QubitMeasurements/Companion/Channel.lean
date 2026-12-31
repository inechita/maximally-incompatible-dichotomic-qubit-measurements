import QubitMeasurements.Companion.Defs

/-!
# Independent classical output channels

A coordinatewise affine transformation of the observed signs is implemented
on a single joint POVM. Both input and output may be biased.
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace QubitSettings.Companion
variable {g : ℕ}


lemma Pos.smul {b : B} (hb : Pos b) {c : ℝ} (hc : 0 ≤ c) : Pos (c • b) := by
  simpa only [Pos, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc] using mul_le_mul_of_nonneg_left (show ‖b.2‖ ≤ b.1 from hb) hc

lemma pos_sum {α : Type*} [Fintype α] {b : α → B} (h : ∀ i, Pos (b i)) :
    Pos (∑ i, b i) := by
  simp only [Pos, Prod.fst_sum, Prod.snd_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => h i)

private lemma sum_bits {M : Type*} [AddCommMonoid M] (f : ℤˣ → M) :
    ∑ s, f s = f 1 + f (-1) := by
  have e : (univ : Finset ℤˣ) = {1, -1} := by
    ext a
    rcases Int.units_eq_one_or a with rfl | rfl <;> simp
  rw [e, sum_pair (by decide)]

def kernel (m : Fin g → ℝ) (t : Sign g) : ℝ := ∏ i, (1 + bit (t i) * m i) / 2

lemma kernel_pos {m : Fin g → ℝ} (hm : ∀ i, |m i| ≤ 1) (t : Sign g) :
    0 ≤ kernel m t := by
  refine prod_nonneg fun i _ => div_nonneg ?_ zero_le_two
  rcases abs_le.mp (hm i) with ⟨hl, hu⟩
  rcases Int.units_eq_one_or (t i) with h | h <;> simp [h] <;> linarith

lemma kernel_total (m : Fin g → ℝ) : ∑ t, kernel m t = 1 := by
  unfold kernel
  rw [← Fintype.prod_sum (fun i (a : ℤˣ) => (1 + bit a * m i) / 2)]
  apply prod_eq_one
  intro i _
  rw [sum_bits]
  simp
  ring

lemma kernel_mean (m : Fin g → ℝ) (i : Fin g) :
    ∑ t, bit (t i) * kernel m t = m i := by
  let f := fun j (a : ℤˣ) => (if j = i then bit a else 1) * ((1 + bit a * m j) / 2)
  have h (t : Sign g) : bit (t i) * kernel m t = ∏ j, f j (t j) := by
    unfold f kernel
    rw [prod_mul_distrib]
    congr 1
    rw [prod_eq_single i] <;> simp_all
  simp_rw [h]
  rw [← Fintype.prod_sum f, prod_eq_single i]
  · rw [sum_bits]
    simp [f]
    ring
  · intro j _ hj
    rw [sum_bits]
    simp [f, hj]
    ring
  · simp

def post (J : Sign g → B) (a r : Fin g → ℝ) (t : Sign g) : B :=
  ∑ s, kernel (fun i => a i + r i * bit (s i)) t • J s

theorem Parent.output {J : Sign g → B} {A : Fin g → B} (h : Parent J A)
    (a r : Fin g → ℝ) (hc : ∀ i, |a i| + |r i| ≤ 1) :
    Parent (post J a r) (fun i => a i • ident + r i • A i) := by
  refine ⟨fun t => pos_sum fun s => (h.1 s).smul (kernel_pos (fun i => ?_) t), ?_, fun i => ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rcases Int.units_eq_one_or (s i) with hs | hs <;> simpa [hs] using hc i
  · unfold post
    rw [sum_comm]
    simp only [← sum_smul, kernel_total, one_smul, h.2.1]
  · unfold post
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp only [← sum_smul, kernel_mean]
    simp only [add_smul, mul_smul, sum_add_distrib,
      ← smul_sum, h.2.1, h.2.2]

end QubitSettings.Companion
