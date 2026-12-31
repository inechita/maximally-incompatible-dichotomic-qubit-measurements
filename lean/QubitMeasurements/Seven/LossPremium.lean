import QubitMeasurements.Seven.LossLift
import QubitMeasurements.Seven.NineExtraBound

/-! Payments on the chart with three marked axes. The same row of coefficients
will be used for both the paid combination and the complementary subdivision. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts A4 Interpolation NineGroups
noncomputable section
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "J" => Fin 7
variable {n N : ℕ} {x : J → V3} {w : Fin n → ℝ}
open MarkedPair (scaled size scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum
  eta eta_range length_bound)
variable {B : Data n} {C D E : Finset (Fin n)}
set_option maxHeartbeats 1500000

def block (C : Finset (Fin n)) (i a : Fin n) : ℤ :=
  (if a = i then 5 else 0) + (if a ∈ C then 6 else 0)

def band (C D : Finset (Fin n)) (i a : Fin n) : ℤ :=
  if i ∈ D then block C i a else if a = i then 1 else 0

def bonus (B : Data n) (i : Fin n) : ℤ := 37 * (B.mass i : ℤ) + 3 * B.credit i

def charge (B : Data n) (u : J → V3) (i : Fin n) : ℝ :=
  4 * NineGroups.q B (scaled u) i + (bonus B i : ℝ)

def Grant (p : Payment) (B : Data n) (l : Fin n → ℤ) : Prop :=
  0 < p.den ∧
  (∀ i j, i ≠ j → entry p.rows i j = p.den * ∑ a, l a * B.form a i j) ∧
  4 * ∑ i, entry p.rows i i * size i ≤ p.den * ∑ a, l a * bonus B a

instance (p : Payment) (B : Data n) (l : Fin n → ℤ) :
    Decidable (Grant p B l) := by unfold Grant; infer_instance

theorem validate {p : Payment} {l : Fin n → ℤ} (hp : Grant p B l) (h : Expansion B x w)
    {u : J → V3} (hu : Directions x u) : 0 ≤ ∑ a, (l a : ℝ) * charge B u a := by
  have hd : 0 < (p.den : ℝ) := by exact_mod_cast hp.1
  have hh : 4 * (∑ i, (entry p.rows i i : ℝ) * (size i : ℝ)) ≤
      (p.den : ℝ) * ∑ a, (l a : ℝ) * (bonus B a : ℝ) := by exact_mod_cast hp.2.2
  have he (i j : J) :
      (entry p.rows i j : ℝ) * inner ℝ (scaled u i) (scaled u j) =
      (if j = i then (entry p.rows i i : ℝ) * (size i : ℝ) else 0) +
        (p.den : ℝ) * (NineGroups.correction B (fun a => l a) i j *
          inner ℝ (scaled u i) (scaled u j)) := by
    by_cases e : j = i
    · subst j
      simp [NineGroups.correction,h.diagonal,scaled_unit hu]
    rw [if_neg e,hp.2.1 i j (Ne.symm e),zero_add]
    simp only [NineGroups.correction,Int.cast_mul,Int.cast_sum,mul_assoc]
  have hb := entry_nonneg p.rows (scaled u)
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Finset.mul_sum] at hb
  rw [NineGroups.collect] at hb
  apply nonneg_of_mul_nonneg_right _ hd
  simp only [charge,mul_add,mul_left_comm (l _ : ℝ) 4,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [hb,hh]

def Paid (B : Data n) (C D E : Finset (Fin n)) : Prop :=
  ∀ i ∈ E, ∃ p, Grant p B (band C D i)

def Supported (w : Fin n → ℝ) (E : Finset (Fin n)) : Prop := ∀ i ∉ E, w i = 0

def Rich (w : Fin n → ℝ) (C D : Finset (Fin n)) : Prop :=
  ∀ i ∈ C, 6 * ∑ j ∈ D, w j ≤ 5 * w i

theorem pool {v : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : Supported w E)
    (hd : Disjoint C D) (hc : C ⊆ E) (hr : Rich w C D)
    (hp : ∀ i ∈ E, 0 ≤ ∑ a, (band C D i a : ℝ) * v a) :
    0 ≤ ∑ i, w i * v i := by
  have ho (i) (hi : i ∈ E) (hn : i ∉ D) : 0 ≤ v i := by
    simpa [band,hn,ite_mul] using hp i hi
  have hj (i) (hi : i ∈ D) : 0 ≤ w i * (5 * v i + 6 * ∑ a ∈ C, v a) := by
    by_cases e : i ∈ E
    · apply mul_nonneg (hw i)
      simpa [band,hi,block,add_mul,ite_mul,Finset.sum_add_distrib,Finset.mul_sum] using hp i e
    rw [hs i e,zero_mul]
  have hD := Finset.sum_nonneg hj
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mul_left_comm (w _) 5,
    ← Finset.mul_sum] at hD
  have hC : (6 * ∑ i ∈ D, w i) * (∑ i ∈ C, v i) ≤ 5 * ∑ i ∈ C, w i * v i := by
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr i hi) (ho i (hc hi) (Finset.disjoint_left.mp hd hi))
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => w i * v i)
    (Finset.subset_univ (C ∪ D)) (by
      intro i _ hi
      by_cases he : i ∈ E
      · exact mul_nonneg (hw i) (ho i he fun a => hi (Finset.mem_union_right C a))
      rw [hs i he,zero_mul])
  rw [Finset.sum_union hd] at h
  linarith only [h,hC,hD]

end

end QubitSettings.Seven.Census.Thirteen.Loss
