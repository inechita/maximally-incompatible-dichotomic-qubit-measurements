import QubitMeasurements.Seven.TenCapFrame

/-! Allow each charged ray to choose either marked column. Both normal vectors share one lower bound. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.OneSide

open Thirteen
open Thirteen.A4
open Thirteen.SixContacts (Form)
open Thirteen.Twin (allowance trace_bound image)
open Paired (Fits correction book)
open Capped (attach pay_piece)

local notation "V3" => EuclideanSpace ℝ (Fin 3)

noncomputable section

variable {n r : ℕ}
local notation "Signs" => Fin n → ℤˣ

def common (v : Bool → Fin n → ℤ) (u : Fin n → V3) :=
  min (‖image (v false) u‖ ^ 2) (‖image (v true) u‖ ^ 2)

theorem common_nonneg (v : Bool → Fin n → ℤ) (u : Fin n → V3) : 0 ≤ common v u :=
  le_min (sq_nonneg _) (sq_nonneg _)

theorem common_at (v : Bool → Fin n → ℤ) (u : Fin n → V3) (t : Bool) :
    common v u ≤ ‖image (v t) u‖ ^ 2 := by
  cases t
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem retain_payments {z u : Fin n → V3} (hu : Directions z u)
    (d : ℕ) (j : Fin n) (v : Bool → Fin n → ℤ) (choice : Fin r → Bool) (m : Fin r → ℤ) (E : Fin r → Form n × Bool)
    (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, m i = 0 ∨ m i = 1)
    (hd : ∀ i, 0 < (attach d j (v (choice i)) (m i) (E i)).den) :
    (∑ i, w i * (m i : ℝ)) * min (common v u) (1 / (d : ℝ)) ≤
      ∑ i, ∑ k, correction (fun a => attach d j (v (choice a)) (m a) (E a)) w i k * inner ℝ (u i) (u k) := by
  rw [Finset.sum_mul]
  have hb (a : Fin r) : 0 ≤ w a * (m a : ℝ) := by
    apply mul_nonneg (hw a)
    rcases hm a with he|he <;> rw [he] <;> norm_num
  have eq := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    (mul_le_mul_of_nonneg_left (min_le_min (common_at v u (choice a)) le_rfl)
      (hb a)).trans (pay_piece hu d j (v (choice a)) (m a) (E a) (hm a) (hd a) (w a) (hw a)))
  apply eq.trans_eq
  simp only [correction,Finset.sum_mul,mul_assoc]
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Fin n)) (t:=Finset.univ (α:=Fin r))]
  simp only [Finset.mul_sum]

theorem paid_frame {z u : Fin n → V3} (hu : Directions z u)
    (d : ℕ) (j : Fin n) (v : Bool → Fin n → ℤ) (choice : Fin r → Bool) (m : Fin r → ℤ) (E : Fin r → Form n × Bool)
    (q : Fin r → Signs → ℤ) (w : Fin r → ℝ)
    (he : ∀ i, Fits (attach d j (v (choice i)) (m i) (E i)) (q i))
    (hm : ∀ i, m i = 0 ∨ m i = 1) (hw : ∀ a, 0 ≤ w a)
    (hs : ∀ s : Signs, 1 - ‖∑ i, s i • z i‖ ^ 2 = 8 * ∑ a, w a * (q a s : ℝ)) :
    2 * errorSq z u + 2 * (∑ i, w i * (m i : ℝ)) * min (common v u) (1 / (d : ℝ)) ≤
      allowance z := by
  let A := fun i => attach d j (v (choice i)) (m i) (E i)
  have ha : ∀ i, Fits (A i) (q i) := he
  rw [mul_assoc (2 : ℝ) (∑ i, w i * (m i : ℝ))]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (retain_payments hu d j v choice m E w hw hm fun i => (he i).1) (by norm_num)))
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

end QubitSettings.Seven.Census.Deletion.Ten.OneSide
