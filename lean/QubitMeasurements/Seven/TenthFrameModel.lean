import QubitMeasurements.Seven.TenthFrameSample

/-! An actual thirteen-contact tuple passes the sign-aware test for every native expansion. Its score is separated by the tangent bound. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

open Interpolation

theorem Input.native_expansion (h : Input x) : ∃ w, Expansion x w := by
  have ht := h.pattern
  rw [native1344] at ht
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked1344.family place1344 h.cap
    (fun t he => (ht t).mpr he)
  have heq : Transport.switch place1344.σ place1344.d x = x := by
    ext i
    simp [Transport.switch,place1344]
  rw [heq] at hs
  refine ⟨fun a => c a / 8,h,fun a => div_nonneg (hp a) (by norm_num),?_⟩
  intro s
  rw [hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold rays
  ring

namespace Sample

theorem sq (i : Fin 7) : ‖tuple i‖^2 = (value (coeff i) (coeff i) : ℝ) / den := by
  rw [← real_inner_self_eq_norm_sq]
  exact dot _ _

theorem entry (i j : Fin 7) :
    inner ℝ (tuple i) (tuple j) = (value (coeff i) (coeff j) : ℝ) / den := dot _ _

theorem v00 : value (coeff 0) (coeff 0) = 1085707 := by decide +kernel
theorem v11 : value (coeff 1) (coeff 1) = 975303 := by decide +kernel
theorem v22 : value (coeff 2) (coeff 2) = 1982343 := by decide +kernel
theorem v33 : value (coeff 3) (coeff 3) = 291368 := by decide +kernel
theorem v44 : value (coeff 4) (coeff 4) = 1287440 := by decide +kernel
theorem v55 : value (coeff 5) (coeff 5) = 1287440 := by decide +kernel
theorem v66 : value (coeff 6) (coeff 6) = 291368 := by decide +kernel
theorem v16 : value (coeff 1) (coeff 6) = 39732 := by decide +kernel
theorem v13 : value (coeff 1) (coeff 3) = -39732 := by decide +kernel
theorem v34 : value (coeff 3) (coeff 4) = 397320 := by decide +kernel
theorem v56 : value (coeff 5) (coeff 6) = 397320 := by decide +kernel
theorem v03 : value (coeff 0) (coeff 3) = 344344 := by decide +kernel
theorem v46 : value (coeff 4) (coeff 6) = 344344 := by decide +kernel
theorem v02 : value (coeff 0) (coeff 2) = 605913 := by decide +kernel

theorem passes (h : Expansion tuple w) : Screen (squares tuple) w := by
  have e := h.entries
  have h0 : w 0 + w 9 = 39732 / 12739243 := by rw [← e.g16]; norm_num [entry,v16,den]
  have h1 : w 1 + w 9 = 39732 / 12739243 := by
    have hp := e.g13
    norm_num [entry,v13,den] at hp
    linarith only [hp]
  have h2 : w 2 - w 9 = 605913 / 12739243 := by rw [← e.g02]; norm_num [entry,v02,den]
  have h3 : w 3 + w 9 = 344344 / 12739243 := by rw [← e.g03]; norm_num [entry,v03,den]
  have h4 : w 4 = 397320 / 12739243 := by rw [← e.g34]; norm_num [entry,v34,den]
  have h5 : w 5 + w 9 = 344344 / 12739243 := by rw [← e.g46]; norm_num [entry,v46,den]
  have h7 : w 7 = 397320 / 12739243 := by rw [← e.g56]; norm_num [entry,v56,den]
  have hl : w 3 + w 4 + w 9 = 741664 / 12739243 := by linarith only [h3,h4]
  have hr : w 5 + w 7 + w 9 = 741664 / 12739243 := by linarith only [h5,h7]
  norm_num [Screen,gain,cost,delta,west,east,left,right,hl,hr,h0,h1,h2,h3,h5,
    squares,sq,v00,v11,v33,v66,den]

theorem inside : ¬ OutsideCut (squares tuple) := by
  unfold OutsideCut tangentSum
  rw [SplitPair.sum7]
  have p0 : prices 0 = 29 := rfl
  have p1 : prices 1 = 28 := rfl
  have p2 : prices 2 = 39 := rfl
  have p3 : prices 3 = 15 := rfl
  have p4 : prices 4 = 32 := rfl
  have p5 : prices 5 = 32 := rfl
  have p6 : prices 6 = 15 := rfl
  norm_num [squares,sq,v00,v11,v22,v33,v44,v55,v66,p0,p1,p2,p3,p4,p5,p6,den]

theorem close_score : 1901 / 1000 < normSum tuple := by
  have h0 : (29193:ℝ) / 100000 < ‖tuple 0‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [sq]
    norm_num [v00,den]
  have h1 : (27669:ℝ) / 100000 < ‖tuple 1‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [sq]
    norm_num [v11,den]
  have h2 : (39447:ℝ) / 100000 < ‖tuple 2‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [sq]
    norm_num [v22,den]
  have h3 : (15123:ℝ) / 100000 < ‖tuple 3‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [sq]
    norm_num [v33,den]
  have h4 : (31790:ℝ) / 100000 < ‖tuple 4‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [sq]
    norm_num [v44,den]
  have h5 : (31790:ℝ) / 100000 < ‖tuple 5‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [sq]
    norm_num [v55,den]
  have h6 : (15123:ℝ) / 100000 < ‖tuple 6‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [sq]
    norm_num [v66,den]
  unfold normSum
  rw [SplitPair.sum7]
  linarith only [h0,h1,h2,h3,h4,h5,h6]

theorem model :
    (∃ w, Expansion tuple w ∧ Root w (squares tuple) ∧ Screen (squares tuple) w ∧
      HeightInterval (squares tuple) w ∧ ¬ Central (squares tuple) w) ∧
    (∃! v, HeightList tuple v) ∧ 1901 / 1000 < normSum tuple ∧
    normSum tuple < benchmark ∧ normSum tuple < R 7 := by
  obtain ⟨v,h⟩ := input.native_expansion
  have he := passes h
  have hh := h.signed_lift h.root
  have hl := h.tangent_bound h.root prices_positive (le_of_not_gt inside)
  exact ⟨⟨v,h,h.root,he,hh.1,h.outside h.root he⟩,hh.2.1,close_score,hl,hl.trans_le benchmark_le_R⟩

end Sample

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
