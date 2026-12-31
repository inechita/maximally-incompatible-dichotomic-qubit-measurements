import QubitMeasurements.Seven.TenA4Bridge

/-! Retain an exact fractional diagonal when a second charged ray cannot pay the original rank-one correction. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Capped

open Thirteen
open Thirteen.A4
open Thirteen.SixContacts (entry Form Row entry_nonneg)
open Thirteen.Twin (allowance trace_bound image)
open Paired (Fits correction book)

local notation "V3" => EuclideanSpace ℝ (Fin 3)

noncomputable section

variable {n r : ℕ}
local notation "Signs" => Fin n → ℤˣ

def basis (j : Fin n) (i : Fin n) : ℤ := if i = j then 1 else 0

/-- A charged generator either retains the specified projection, or uses
one positive diagonal coefficient in the correction. Its image on a
unit vector is exactly one, irrespective of the physical directions. -/
def attach (d : ℕ) (j : Fin n) (v : Fin n → ℤ) (m : ℤ) (e : Form n × Bool) : Form n :=
  ⟨d * e.1.den, if m = 0 then e.1.rows else
    (if e.2 then (d * e.1.den, v) else (e.1.den, basis j)) :: e.1.rows⟩

theorem pay_row (l : List (Row n)) (u : Fin n → V3) (w : ℕ) (v : Fin n → ℤ) :
    (w : ℝ) * ‖image v u‖ ^ 2 ≤
      ∑ i, ∑ j, (entry ((w,v) :: l) i j : ℝ) * inner ℝ (u i) (u j) := by
  rw [← real_inner_self_eq_norm_sq,image,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  simp only [entry,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,
    Finset.sum_add_distrib,mul_assoc]
  apply le_trans _ (le_add_of_nonneg_right (entry_nonneg l u))
  exact le_of_eq (by simp only [mul_left_comm])

theorem pay_piece {z u : Fin n → V3} (hu : Directions z u)
    (d : ℕ) (j : Fin n) (v : Fin n → ℤ) (m : ℤ) (e : Form n × Bool)
    (hm : m = 0 ∨ m = 1) (hd : 0 < (attach d j v m e).den)
    (w : ℝ) (hw : 0 ≤ w) :
    w * (m : ℝ) * min (‖image v u‖ ^ 2) (1 / (d : ℝ)) ≤
      w / (attach d j v m e).den *
        ∑ i, ∑ k, (entry (attach d j v m e).rows i k : ℝ) * inner ℝ (u i) (u k) := by
  rcases hm with rfl | rfl
  · rw [Int.cast_zero,mul_zero,zero_mul]
    exact mul_nonneg (div_nonneg hw (by positivity)) (entry_nonneg _ _)
  change 0 < d * e.1.den at hd
  have hp : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,zero_mul] at hd
    exact lt_irrefl _ hd
  have hq : 0 < e.1.den := by
    by_contra! h
    rw [show e.1.den = 0 by omega,mul_zero] at hd
    exact lt_irrefl _ hd
  have ha : (0 : ℝ) < d := by exact_mod_cast hp
  have hb : (0 : ℝ) < e.1.den := by exact_mod_cast hq
  rw [Int.cast_one,mul_one]
  by_cases h : e.2 = true
  · simp only [attach,one_ne_zero,if_false,h,if_true]
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hw) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pay_row e.1.rows u (d * e.1.den) v) (div_nonneg hw (by positivity)))
    exact le_of_eq (by push_cast; field_simp)
  · simp only [attach,one_ne_zero,if_false,h]
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hw) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pay_row e.1.rows u e.1.den (basis j)) (div_nonneg hw (by positivity)))
    have he : image (basis j) u = u j := by simp [image,basis]
    rw [he,hu.unit,one_pow]
    exact le_of_eq (by push_cast; field_simp)

theorem retain_payments {z u : Fin n → V3} (hu : Directions z u)
    (d : ℕ) (j : Fin n) (v : Fin n → ℤ) (m : Fin r → ℤ) (E : Fin r → Form n × Bool)
    (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, m i = 0 ∨ m i = 1)
    (hd : ∀ i, 0 < (attach d j v (m i) (E i)).den) :
    (∑ i, w i * (m i : ℝ)) * min (‖image v u‖ ^ 2) (1 / (d : ℝ)) ≤
      ∑ i, ∑ k, correction (fun a => attach d j v (m a) (E a)) w i k * inner ℝ (u i) (u k) := by
  rw [Finset.sum_mul]
  have eq := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    pay_piece hu d j v (m a) (E a) (hm a) (hd a) (w a) (hw a))
  apply eq.trans_eq
  simp only [correction,Finset.sum_mul,mul_assoc]
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Fin n)) (t:=Finset.univ (α:=Fin r))]
  simp only [Finset.mul_sum]

theorem paid_frame {z u : Fin n → V3} (hu : Directions z u)
    (d : ℕ) (j : Fin n) (v : Fin n → ℤ) (m : Fin r → ℤ) (E : Fin r → Form n × Bool)
    (q : Fin r → Signs → ℤ) (w : Fin r → ℝ)
    (he : ∀ i, Fits (attach d j v (m i) (E i)) (q i))
    (hm : ∀ i, m i = 0 ∨ m i = 1) (hw : ∀ a, 0 ≤ w a)
    (hs : ∀ s : Signs, 1 - ‖∑ i, s i • z i‖ ^ 2 = 8 * ∑ a, w a * (q a s : ℝ)) :
    2 * errorSq z u + 2 * (∑ i, w i * (m i : ℝ)) * min (‖image v u‖ ^ 2) (1 / (d : ℝ)) ≤
      allowance z := by
  let A := fun i => attach d j v (m i) (E i)
  have ha : ∀ i, Fits (A i) (q i) := he
  rw [mul_assoc (2 : ℝ) (∑ i, w i * (m i : ℝ))]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (retain_payments hu d j v m E w hw hm fun i => (he i).1) (by norm_num)))
    (trace_bound hu _ _ ?_ ?_ (book A q w ha hw))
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

end QubitSettings.Seven.Census.Deletion.Ten.Capped
