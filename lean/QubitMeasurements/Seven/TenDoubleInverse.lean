import QubitMeasurements.Seven.TenDoublePrice

/-! Mixed signed six-column Gram tests for the two double-flip masks. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

open Thirteen.A4 (row Directions frame_square trace_free budget errorSq)
open Thirteen.Twin (image corr)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Fin 6
local notation "J" => Fin 16
local notation "K" => Fin 64

set_option maxHeartbeats 1800000

structure MatrixTest where
  slots : J → K
  tri : I → I → ℤ
  dual : I → I → J → ℤ

def char (m : K) (i : I) : ℤ := (Slack.word m i.succ : ℤ)

def target (a b i j : I) : ℤ :=
  if a = b then (if j = i then 4 else 0) else
    (if i = a then (if j = b then 4 else 0) else 0) +
    (if i = b then (if j = a then 4 else 0) else 0)

def Calibrated (T : MatrixTest) (S : Finset K) : Prop :=
  (∀ j : J, Slack.word (T.slots j) 0 = Slack.word (T.slots j) 1) ∧
  (∀ i : I, ∑ a, (T.tri i a)^2 = 3) ∧
  (∀ i : Fin 10, T.slots (Fin.natAdd 6 i) ∈ S) ∧
  (∀ a b : I, ∀ i : I, T.dual a b (Fin.castAdd 10 i) =
    if a = b then 1 else T.tri i a * T.tri i b) ∧
  (∀ a b : I, ∑ j, T.dual a b j = if a = b then 4 else 0) ∧
  (∀ a b i j : I, ∑ k, T.dual a b k * (char (T.slots k) i * char (T.slots k) j) =
    target a b i j)

instance (T : MatrixTest) (S : Finset K) : Decidable (Calibrated T S) := by
  unfold Calibrated
  infer_instance

noncomputable def charge (T : MatrixTest) (x : Fin 7 → V) (k : I) : ℝ :=
  (1 - ‖row x (T.slots (Fin.castAdd 10 k))‖^2) / 8

theorem charge_nonneg (T : MatrixTest) {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1) (k : I) :
    0 ≤ charge T x k := by
  have h : ‖row x (T.slots (Fin.castAdd 10 k))‖ ≤ 1 := maxSignedSum_le_iff.mp hc _
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [one_pow] at h'
  exact div_nonneg (sub_nonneg.mpr h') (by norm_num)

theorem expand (x : Fin 7 → V) (m : K) (h : Slack.word m 0 = Slack.word m 1) :
    ‖row x m‖^2 = ∑ i : I, ∑ j : I, ((char m i * char m j : ℤ) : ℝ) *
      ⟪merged x i,merged x j⟫ := by
  have hh : row x m = ∑ i : I, Slack.word m i.succ • merged x i := by
    simp [row, merged, Fin.sum_univ_succ, smul_add, add_assoc, h]
  rw [hh,← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Int.units_eq_one_or (Slack.word m i.succ) with hi|hi <;>
    rcases Int.units_eq_one_or (Slack.word m j.succ) with hj|hj <;>
    simp [char, hi,hj,Units.smul_def]

variable {T : MatrixTest} {S : Finset K} {x : Fin 7 → V}

theorem sum_squares (h : Calibrated T S) (x : Fin 7 → V) (a b : I) :
    (∑ k, (T.dual a b k : ℝ) * ‖row x (T.slots k)‖^2) =
    if a = b then 4 * ∑ i, ‖merged x i‖^2 else 8 * ⟪merged x a,merged x b⟫ := by
  have hp (i j : I) :
      ∑ k, (T.dual a b k : ℝ) * ((char (T.slots k) i * char (T.slots k) j : ℤ) : ℝ) =
        (target a b i j : ℝ) := by exact_mod_cast (h.2.2.2.2.2 a b i j)
  have he (k : J) := expand x (T.slots k) (h.1 k)
  simp_rw [he,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=J)) (t:=Finset.univ (α:=I)),
    ← Finset.sum_mul, hp]
  have cast_if' (p : Prop) [Decidable p] (x y : ℤ) :
      ((if p then x else y : ℤ) : ℝ) = if p then (x : ℝ) else (y : ℝ) := by
    split <;> rfl
  by_cases e : a = b
  · simp [target,e,cast_if',ite_mul]
  · simp [target,e,cast_if',add_mul,ite_mul,Finset.sum_add_distrib]
    rw [real_inner_comm (merged x a) (merged x b)]
    ring

theorem interpolation (h : Calibrated T S) (hx : Transport.Exact x S) (a b : I) :
    (∑ i : I, charge T x i * (if a = b then 1 else (T.tri i a : ℝ)*T.tri i b)) =
    if a = b then (1 - ∑ i, ‖merged x i‖^2) / 2 else -⟪merged x a,merged x b⟫ := by
  have base : ∑ k, (T.dual a b k : ℝ) = if a=b then 4 else 0 := by
    exact_mod_cast (h.2.2.2.2.1 a b)
  have ht (i : Fin 10) : ‖row x (T.slots (Fin.natAdd 6 i))‖^2 = 1 :=
    (sub_eq_zero.mp ((hx _).mpr (h.2.2.1 i))).symm
  have eq : ∑ k, (T.dual a b k : ℝ) * (1-‖row x (T.slots k)‖^2) =
      8 * (∑ i : I, charge T x i * (if a = b then 1 else (T.tri i a : ℝ)*T.tri i b)) := by
    rw [Fin.sum_univ_add (a:=6) (b:=10), Finset.mul_sum]
    simp only [ht,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.2.2.2.1]
    unfold charge
    split <;> push_cast <;> ring
  have de : (∑ k, (T.dual a b k : ℝ) * (1-‖row x (T.slots k)‖^2)) =
      (∑ k, (T.dual a b k : ℝ)) - ∑ k, (T.dual a b k : ℝ) * ‖row x (T.slots k)‖^2 := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  rw [de,base,sum_squares h x a b] at eq
  by_cases e : a = b <;> simp [e] at eq ⊢ <;> linarith only [eq]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
