import QubitMeasurements.Seven.TenA4Geometry

/-! A marked rank-one payment plus freely scaled unmarked frames. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Paired

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation
open Thirteen
open Thirteen.A4
open Thirteen.Twin (image long short compare_image)
open Thirteen.SixContacts (entry Form entry_nonneg)
open Thirteen.Twin (allowance trace_bound)

noncomputable section

variable {S : Finset (Fin 64)}

variable {n r : ℕ}

local notation "Signs" => Fin n → ℤˣ

/-- The trace comparison includes the exact slack at the all-positive sign.
This also allows a scaled sum of squares on any unmarked generator. -/
def Fits (a : Form n) (q : Signs → ℤ) : Prop :=
  0 < a.den ∧
    3 * ((∑ i, ∑ j, entry a.rows i j) - 8 * (a.den : ℤ) * q 1) ≤ ∑ i, entry a.rows i i ∧
    ∀ i j, i ≠ j → (a.den : ℤ) * SixContacts.mixed q i j = entry a.rows i j

instance (a : Form n) (q : Signs → ℤ) : Decidable (Fits a q) := by
  unfold Fits
  infer_instance

def correction (A : Fin r → Form n) (w : Fin r → ℝ) (i j : Fin n) :=
  ∑ a, w a / (A a).den * (entry (A a).rows i j : ℝ)

theorem book (A : Fin r → Form n) (q : Fin r → Signs → ℤ) (w : Fin r → ℝ)
    (ha : ∀ i, Fits (A i) (q i)) (hw : ∀ a, 0 ≤ w a) :
    3 * ((∑ i, ∑ j, correction A w i j) - 8 * ∑ a, w a * (q a 1 : ℝ)) ≤
      ∑ i, correction A w i i := by
  have hh (i : Fin n) : (∑ j, correction A w i j) =
      ∑ a, w a / (A a).den * ∑ j, (entry (A a).rows i j : ℝ) := by
    unfold correction
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  simp_rw [hh]
  unfold correction
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Fin n)),Finset.mul_sum,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have ht : 3 * ((∑ i, ∑ j, (entry (A a).rows i j : ℝ)) -
      8 * ((A a).den : ℝ) * (q a 1 : ℝ)) ≤ ∑ i, (entry (A a).rows i i : ℝ) := by
    exact_mod_cast (ha a).2.1
  have hd : (0 : ℝ) < (A a).den := by exact_mod_cast (ha a).1
  simp only [← Finset.mul_sum] at ht ⊢
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ht (hw a)]

theorem retain (A : Fin r → Form n) (w : Fin r → ℝ) (u : Fin n → V3)
    (hw : ∀ a, 0 ≤ w a) (b : Fin r) (v : Fin n → ℤ)
    (hv : A b = ⟨1,[(1,v)]⟩) :
    w b * ‖image v u‖ ^ 2 ≤ ∑ i, ∑ j, correction A w i j * inner ℝ (u i) (u j) := by
  have hb := Finset.single_le_sum
    (f := fun a => w a / (A a).den *
      ∑ i, ∑ j, (entry (A a).rows i j : ℝ) * inner ℝ (u i) (u j))
    (fun a _ => mul_nonneg (div_nonneg (hw a) (by positivity)) (entry_nonneg _ _))
    (Finset.mem_univ b)
  refine le_trans ?_ (le_trans hb (le_of_eq ?_))
  · rw [hv, ← real_inner_self_eq_norm_sq, image, sum_inner]
    simp [entry,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]
  · simp only [correction,Finset.sum_mul,mul_assoc]
    simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Fin n)) (t:=Finset.univ (α:=Fin r))]
    simp only [Finset.mul_sum]

theorem frame_bound {z u : Fin n → V3} (hu : Directions z u)
    (A : Fin r → Form n) (q : Fin r → Signs → ℤ) (w : Fin r → ℝ)
    (ha : ∀ i, Fits (A i) (q i)) (hw : ∀ a, 0 ≤ w a)
    (hs : ∀ s : Signs, 1 - ‖∑ i, s i • z i‖ ^ 2 = 8 * ∑ a, w a * (q a s : ℝ))
    (b : Fin r) (v : Fin n → ℤ) (hv : A b = ⟨1,[(1,v)]⟩) :
    2 * errorSq z u + 2 * w b * ‖image v u‖^2 ≤ allowance z := by
  rw [mul_assoc (2 : ℝ) (w b)]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (retain A w u hw b v hv)
    (by norm_num))) (trace_bound hu _ _ ?_ ?_ (book A q w ha hw))
  · simpa only [Pi.one_apply,one_smul] using hs 1
  intro i j hij
  have hm : (∑ a, w a * (q a 1 : ℝ)) - (∑ a, w a * (q a (SixContacts.flip 1 i) : ℝ)) -
      (∑ a, w a * (q a (SixContacts.flip 1 j) : ℝ)) +
      (∑ a, w a * (q a (SixContacts.flip (SixContacts.flip 1 i) j) : ℝ)) = correction A w i j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hd : (0 : ℝ) < (A a).den := by exact_mod_cast (ha a).1
    rw [← (ha a).2.2 i j hij]
    unfold SixContacts.mixed
    push_cast
    field_simp
  linarith only [hm,SixContacts.square_diff z hij,hs 1,hs (SixContacts.flip 1 i),
    hs (SixContacts.flip 1 j),hs (SixContacts.flip (SixContacts.flip 1 i) j)]

end

end QubitSettings.Seven.Census.Deletion.Ten.Paired
