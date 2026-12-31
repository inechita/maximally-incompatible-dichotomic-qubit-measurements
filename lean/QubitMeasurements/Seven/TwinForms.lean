import QubitMeasurements.Seven.OmitResidual

/-! A charged frame estimate with arbitrary all-plus slack. One specified row of the correction is retained. -/

namespace QubitSettings.Seven.Census.Thirteen.Twin

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

variable {n r : ℕ}
local notation "Signs" => Fin n → ℤˣ

def Fit (v : Fin n → ℤ) (q : Signs → ℤ) : Prop :=
  3 * ((∑ i, ∑ j, v i*v j) - 8*q 1) ≤ (∑ i, v i*v i) ∧
    ∀ i j, i ≠ j → SixContacts.mixed q i j = v i*v j

instance (v : Fin n → ℤ) (q : Signs → ℤ) : Decidable (Fit v q) := by
  unfold Fit
  infer_instance

def corr (A : Fin r → Fin n → ℤ) (w : Fin r → ℝ) (i j : Fin n) :=
  ∑ a, w a * ((A a i : ℝ)*A a j)
def image (v : Fin n → ℤ) (u : Fin n → V3) : V3 := ∑ i, (v i : ℝ) • u i

def FitsTable (A : Fin r → Fin n → ℤ) (q : Fin r → Signs → ℤ) := ∀ a, Fit (A a) (q a)
instance (A : Fin r → Fin n → ℤ) (q : Fin r → Signs → ℤ) : Decidable (FitsTable A q) := by
  unfold FitsTable
  infer_instance

theorem book (A : Fin r → Fin n → ℤ) (q : Fin r → Signs → ℤ) (w : Fin r → ℝ)
    (ha : FitsTable A q) (hw : ∀ a, 0 ≤ w a) :
    3 * ((∑ i, ∑ j, corr A w i j) - 8 * ∑ a, w a * (q a 1 : ℝ)) ≤ ∑ i, corr A w i i := by
  have hh (i : Fin n) : (∑ j, corr A w i j) =
      ∑ a, w a * ∑ j, ((A a i : ℝ) * A a j) := by
    unfold corr
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  simp_rw [hh]
  unfold corr
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Fin n)),Finset.mul_sum,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have ht : 3*((∑ i, ∑ j, (A a i : ℝ)*A a j)-8*(q a 1 : ℝ)) ≤
      ∑ i, (A a i : ℝ)*A a i := by exact_mod_cast (ha a).1
  simp only [← Finset.mul_sum] at ht ⊢
  linarith only [mul_le_mul_of_nonneg_left ht (hw a)]

theorem retain (A : Fin r → Fin n → ℤ) (w : Fin r → ℝ) (u : Fin n → V3)
    (hw : ∀ a, 0 ≤ w a) (b : Fin r) :
    w b * ‖image (A b) u‖^2 ≤ ∑ i, ∑ j, corr A w i j * inner ℝ (u i) (u j) := by
  have hb := Finset.single_le_sum (f:=fun a => w a * ‖image (A a) u‖^2)
    (fun a _ => mul_nonneg (hw a) (sq_nonneg _)) (Finset.mem_univ b)
  apply hb.trans_eq
  simp only [corr,Finset.sum_mul,mul_assoc]
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Fin n)) (t:=Finset.univ (α:=Fin r))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← real_inner_self_eq_norm_sq,image,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum,mul_left_comm]

end

end QubitSettings.Seven.Census.Thirteen.Twin
