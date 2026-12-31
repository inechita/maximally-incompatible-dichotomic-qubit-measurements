import QubitMeasurements.Seven.OmitData50

/-! The -- corner alone is absent from each centered sign square.
The missing deficit is exactly eight times a positive number. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Face (A B C P : V3) (d : ℝ) : Prop where
  paid : 0 < d
  angle : inner ℝ B C = -d
  next : inner ℝ P B = d
  last : inner ℝ P C = d
  radial : ‖P‖^2 + ‖B‖^2 + ‖C‖^2 + 2*d = 1
  flip : ‖A‖^2 ≤ inner ℝ A (P+B+C)
  deficit : 1 - ‖P-B-C‖^2 = 8*d

theorem face_aux (A B C P : V3) (hp : ‖P+B+C‖^2 = 1)
    (hj : ‖P-B+C‖^2 = 1) (hk : ‖P+B-C‖^2 = 1) (hm : ‖P-B-C‖^2 < 1)
    (hf : ‖P+B+C-A-A‖^2 ≤ 1) : Face A B C P (-inner ℝ B C) := by
  have he : ‖A‖^2 ≤ inner ℝ A (P+B+C) := by
    rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,
      real_inner_self_eq_norm_sq,real_inner_comm A] at hf
    linarith
  constructor
  all_goals first | exact he | rfl | (
    simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left]
      at hp hj hk hm ⊢
    linarith)

structure Four (U V W h : V3) : Prop where
  first : ‖U+V+W-h‖^2 = 4
  mass : ‖U‖^2 + ‖V‖^2 + ‖W‖^2 + ‖h‖^2 = 4
  u : inner ℝ U h = inner ℝ V W
  v : inner ℝ V h = inner ℝ U W
  w : inner ℝ W h = inner ℝ U V

theorem four_aux (U V W h : V3)
    (h0 : ‖U+V+W-h‖^2 = 4) (h1 : ‖U-V-W-h‖^2 = 4)
    (h2 : ‖-U+V-W-h‖^2 = 4) (h3 : ‖-U-V+W-h‖^2 = 4) : Four U V W h := by
  refine ⟨h0,?_,?_,?_,?_⟩
  all_goals
    simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,inner_neg_left,
      norm_neg] at h0 h1 h2 h3
    linarith

theorem walsh (K L M N : V3) :
    ‖K-L+M+N‖^2 + ‖K+L-M+N‖^2 + ‖K+L+M-N‖^2 + ‖K-L-M-N‖^2 =
    4*(‖K‖^2 + ‖L‖^2 + ‖M‖^2 + ‖N‖^2) := by
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left]
  ring

variable {z : Fin 7 → V3}

theorem hit (h : Omissions.Input z) {i : Fin 16} (hi : i ∉ missing) :
    ‖∑ j, words i j • z j‖ ^ 2 = 1 := (h.pattern i).mpr hi

theorem at_most (h : Omissions.Input z) (s : Fin 7 → ℤˣ) :
    ‖∑ j, s j • z j‖ ^ 2 ≤ 1 :=
  (pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp h.cap s) 2).trans (by norm_num)

theorem miss (h : Omissions.Input z) {i : Fin 16} (hi : i ∈ missing) :
    ‖∑ j, words i j • z j‖ ^ 2 < 1 :=
  lt_of_le_of_ne (at_most h _) (fun e => (h.pattern i).mp e hi)

theorem twice {x y : V3} (h : ‖y‖^2 = 1) (he : x = y+y) : ‖x‖^2 = 4 := by
  rw [he,norm_add_sq_real,real_inner_self_eq_norm_sq,h]
  norm_num

end

end QubitSettings.Seven.Census.Thirteen.Omissions
