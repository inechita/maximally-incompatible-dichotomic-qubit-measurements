import QubitMeasurements.Seven.LossFrame

/-! Split a nonnegative expansion at the least core coefficient. If the
weighted inequality is unavailable, the saturated expression has a missing
core slot. Its other new slots are the very same blocks used for payment. -/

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

structure Blend (w : Fin n → ℝ) (C D E : Finset (Fin n)) (i : Fin n)
    (u v : Fin n → ℝ) : Prop where
  first : ∀ j, 0 ≤ u j
  second : ∀ j, 0 ≤ v j
  left : Supported u (E.erase i)
  right : Supported v D
  identity : ∀ j, w j = u j + 5 * v j + if j ∈ C then 6 * ∑ a, v a else 0

theorem blend (hw : ∀ i, 0 ≤ w i) (hs : Supported w E) (hd : Disjoint C D)
    (hc : C ⊆ E) (hr : ¬ Rich w C D) :
    ∃ i ∈ C, ∃ u v, Blend w C D E i u v := by
  unfold Rich at hr
  push Not at hr
  obtain ⟨j,hj,hj'⟩ := hr
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image C w ⟨j,hj⟩
  have hlt : 5 * w i < 6 * ∑ a ∈ D, w a :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hmin j hj) (by norm_num)) hj'
  have hpos : 0 < 6 * ∑ a ∈ D, w a := lt_of_le_of_lt (mul_nonneg (by norm_num) (hw i)) hlt
  let t := w i / (6 * ∑ a ∈ D, w a)
  have ht : 0 ≤ t := div_nonneg (hw i) hpos.le
  have ht' : 5 * t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ hpos,one_mul]
    exact hlt.le
  let v := fun j => if j ∈ D then t * w j else 0
  let u := fun j => w j - 5 * v j - if j ∈ C then w i else 0
  have hv : 6 * ∑ a, v a = w i := by
    simp only [v,Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum]
    calc
      _ = t * (6 * ∑ a ∈ D, w a) := by ring
      _ = _ := div_mul_cancel₀ _ hpos.ne'
  refine ⟨i,hi,u,v,?_,?_,?_,?_,?_⟩
  · intro a
    by_cases e : a ∈ C
    · have hn := Finset.disjoint_left.mp hd e
      simpa [u,v,e,hn,sub_nonneg] using hmin a e
    by_cases d : a ∈ D
    · have hl := mul_le_mul_of_nonneg_right ht' (hw a)
      simp only [u,v,if_pos d,if_neg e]
      linarith only [hl]
    simpa [u,v,e,d] using hw a
  · intro a
    exact ite_nonneg (mul_nonneg ht (hw a)) le_rfl
  · intro a ha
    by_cases e : a = i
    · subst a
      simp [u,v,hi,Finset.disjoint_left.mp hd hi]
    have hn : a ∉ E := fun he' => ha (Finset.mem_erase.mpr ⟨e,he'⟩)
    have hn' : a ∉ C := fun h => hn (hc h)
    simp [u,v,hn',hs a hn]
  · intro a ha
    simp [v,ha]
  · intro a
    rw [hv]
    unfold u
    ring

def component (B : Data n) (a b : J) (i : Fin n) : ℤ :=
  if a = b then (B.mass i : ℤ) else B.form i a b

def packRow (C : Finset (Fin n)) (F : Fin n → ℤ) (i : Fin n) : ℤ :=
  5 * F i + 6 * ∑ a ∈ C, F a

theorem Blend.combine {u v : Fin n → ℝ} {i : Fin n} (hb : Blend w C D E i u v) (F : Fin n → ℤ) :
    ∑ j, w j * (F j : ℝ) =
    (∑ j, u j * (F j : ℝ)) + ∑ j, v j * (packRow C F j : ℝ) := by
  have aux (j) := congrArg (fun t : ℝ => t * (F j : ℝ)) (hb.identity j)
  simp only [aux,packRow,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,
    add_mul,mul_add,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_mem,
    Finset.univ_inter,mul_assoc (5 : ℝ) (v _),mul_left_comm (v _) 5,← Finset.sum_mul,← Finset.mul_sum]
  ring

end

end QubitSettings.Seven.Census.Thirteen.Loss
