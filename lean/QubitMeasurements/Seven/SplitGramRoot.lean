import QubitMeasurements.Seven.SplitGramLead

/-! Eliminate the inverse squared final axis and retain exactly the positive joint solutions. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {X Y J K V U p q r s : ℝ}

/-- A candidate must keep both inverse lengths positive, even after elimination. -/
structure Root (X Y J K V U p : ℝ) : Prop where
  pos : 0 < p
  sign : 0 < margin X Y J K p
  equation :
    let a := X*Y-J*K
    let b := tilt X Y J K
    let c := cost0 X Y J K V U
    let d := cost1 X Y J K V U
    let A := V*U-K*J
    let B := tilt V U K J
    let C := cost0 V U K J Y X
    let D := cost1 V U K J Y X
    (b*D+d*C)*p^2 + (c*C+D*a-A*d-B*b)*p = A*c+B*a

structure Domain (X Y J K V U : ℝ) : Prop where
  x : 0 < X
  y : 0 < Y
  j : 0 < J
  k : 0 < K
  v : 0 < V
  u : 0 < U
  first : J*K < X*Y
  second : K*J < V*U

theorem Expansion.domain (h : Expansion x w) :
    Domain (left w) (right w) (gap w) (loss w) (west w) (east w) :=
  ⟨h.left_pos,h.right_pos,h.gap_pos,h.loss_pos,h.west_pos,h.east_pos,h.paired,h.dual_paired⟩

theorem Joint.unique (h : Joint X Y J K V U p q) (k : Joint X Y J K V U r s)
    (t : Domain X Y J K V U) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    p = r ∧ q = s := by
  have a := leading_pos t.x t.y t.j t.k t.v t.u t.first
  have b := leading_pos t.v t.u t.k t.j t.y t.x t.second
  rw [show cost1 Y X J K U V = cost1 X Y J K V U by unfold cost1; ring,
      show cost0 Y X J K U V = cost0 X Y J K V U by unfold cost0; ring] at b
  have h₁ := costs_pos t.x t.y t.j t.k t.v t.u
  have h₂ := costs_pos t.v t.u t.k t.j t.y t.x
  exact (balance_iff.mp h.first).unique (balance_iff.mp h.second)
    (balance_iff.mp k.first) (balance_iff.mp k.second) (sub_pos.mpr t.first)
    h₁.1 h₁.2 (sub_pos.mpr t.second) h₂.1 h₂.2 a b hp hq hr hs

theorem Joint.root (h : Joint X Y J K V U p q) (t : Domain X Y J K V U)
    (hp : 0 < p) (hq : 0 < q) : Root X Y J K V U p := by
  refine ⟨hp,?_,(balance_iff.mp h.first).quadratic (balance_iff.mp h.second)⟩
  rw [h.first]
  exact mul_pos hq (charge_pos t.x t.y t.j t.k t.v t.u hp)

theorem Root.restore (h : Root X Y J K V U p) (t : Domain X Y J K V U) :
    ∃ q, 0 < q ∧ Joint X Y J K V U p q := by
  have hc := charge_pos t.x t.y t.j t.k t.v t.u h.pos
  let q := margin X Y J K p / charge X Y J K V U p
  have hq : margin X Y J K p = q * charge X Y J K V U p :=
    (div_mul_cancel₀ _ hc.ne').symm
  have ht := costs_pos t.x t.y t.j t.k t.v t.u
  exact ⟨q,div_pos h.sign hc,hq,balance_iff.mpr
    ((balance_iff.mp hq).lift_root ht.1 ht.2 h.pos h.equation)⟩

theorem Root.unique (h : Root X Y J K V U p) (k : Root X Y J K V U r)
    (t : Domain X Y J K V U) : p = r := by
  obtain ⟨q,hq,h₁⟩ := h.restore t
  obtain ⟨s,hs,h₂⟩ := k.restore t
  exact (h₁.unique h₂ t h.pos hq k.pos hs).1

theorem Expansion.unique_axis (h : Expansion x w) :
    ∃! p, Root (left w) (right w) (gap w) (loss w) (west w) (east w) p := by
  have hr := h.joint_eq.root h.domain h.inverses.1 h.inverses.2
  exact ⟨invZ x,hr,fun _ he => he.unique hr h.domain⟩

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
