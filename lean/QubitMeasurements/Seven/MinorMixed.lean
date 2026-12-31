import QubitMeasurements.Seven.MinorBlend
import QubitMeasurements.Seven.MinorOrthogonal
import QubitMeasurements.Seven.MinorChamber

/-!
# Mixed minors for the other two high-contact rank exclusions

The row list is a,b,u,v and the column list is a,b,u,p. The extra
combination w witnesses strict separation of a and b from antiparallelism.
All pairings used in the sign checks involve disjoint column supports.
-/

namespace QubitSettings.Seven.Census.Minor

open Cone
local notation "V3" => EuclideanSpace ℝ (Fin 3)

structure Mixed where
  a : Combination
  b : Combination
  u : Combination
  v : Combination
  w : Combination
  p : Combination

variable {n : ℕ}

def Mixed.Valid (s : Mixed) (D : Directions n) : Prop :=
  StrictSign D s.a s.b (-1) ∧ StrictSign D s.a s.w 1 ∧ StrictSign D s.b s.w 1 ∧
  Vanishes D s.a s.u ∧ Vanishes D s.a s.v ∧ Vanishes D s.b s.u ∧ Vanishes D s.b s.v ∧
  StrictSign D s.u s.v 1 ∧ StrictSign D s.u s.p (-1) ∧ StrictSign D s.v s.p 1

instance (s : Mixed) (D : Directions n) : Decidable (s.Valid D) := by
  unfold Mixed.Valid
  infer_instance

theorem Mixed.Valid.exclude {s : Mixed} {D : Directions n} (h : s.Valid D)
    {x : Fin 7 → V3} {c : Fin n → ℝ}
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hc : ∀ i, 0 < c i) : False := by
  obtain ⟨ab, aw, bw, au, av, bu, bv, uv, up, vp⟩ := h
  exact mixed_block (blend x s.a) (blend x s.b) (blend x s.u) (blend x s.v)
    (blend x s.w) (blend x s.p) (by simpa using ab.sign hg hc)
    (by simpa using aw.sign hg hc) (by simpa using bw.sign hg hc)
    (au.inner_eq hg) (av.inner_eq hg) (bu.inner_eq hg) (bv.inner_eq hg)
    (by simpa using uv.sign hg hc) (by simpa using up.sign hg hc) (by simpa using vp.sign hg hc)

def mix00 : Mixed where
  a := ![1, 0, 0, 0, 0, 0, 0]
  b := ![0, 1, 0, 0, 0, 0, 0]
  u := ![0, 0, 0, 0, 1, 1, 0]
  v := ![0, 0, 0, 1, 0, 0, 0]
  w := ![0, 0, 1, 0, 0, 0, -1]
  p := ![0, 0, 1, 0, 0, 0, 0]

def mix09 : Mixed where
  a := ![1, 0, 0, 0, 0, 0, 0]
  b := ![0, 1, 0, 0, 0, 0, 0]
  u := ![0, 0, 1, 1, 0, 0, 0]
  v := ![0, 0, 0, 0, 1, 1, 0]
  w := ![0, 0, 0, 0, 0, 0, -1]
  p := ![0, 0, 0, 0, 0, 0, 1]

set_option maxHeartbeats 12000000 in
theorem valid00 : mix00.Valid (decode High.codes00) := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem valid09 : mix09.Valid (decode High.codes09) := by decide +kernel

end QubitSettings.Seven.Census.Minor
