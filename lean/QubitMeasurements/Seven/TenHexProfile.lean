import QubitMeasurements.Seven.TenHexValues

/-! Common and branch-specific tests on twelve-word masks.
Strict slack at omitted opposite rows is read from the full masks. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Thirteen.A4 (row)
open Thirteen.Doubled (Tri triple)
open Sparse (normal)
open Transport (Exact)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2200000

def Base (S : Finset (Fin 64)) : Prop :=
  3 ∈ S ∧ 12 ∈ S ∧ 15 ∈ S ∧ 48 ∈ S ∧ 51 ∈ S ∧ 60 ∈ S ∧ 0 ∉ S

def Choice (S : Finset (Fin 64)) (p o b : Fin 64) (flat : Bool) : Prop :=
  p ∈ S ∧ b ∉ S ∧ (if flat then o ∈ S else o ∉ S)

def Profile (S : Finset (Fin 64)) (p : Fin 64) (flow : Bool) : Prop :=
  Base S ∧ (Choice S 19 28 44 (!flow) ∨ Choice S 28 19 35 (!flow)) ∧
  ((p = 7 ∧ Choice S 7 52 56 false) ∨ (p = 52 ∧ Choice S 52 7 11 false)) ∧
  Choice S 49 13 14 flow

instance (S : Finset (Fin 64)) (p : Fin 64) (flow : Bool) :
    Decidable (Profile S p flow) := by
  unfold Profile Base Choice
  cases flow <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] <;>
    infer_instance

structure Live (x : Fin 7 → V) (S : Finset (Fin 64)) : Prop where
  cap : maxSignedSum x ≤ 1
  exactMask : Exact x S
  pos : ∀ i, 0 < ‖x i‖

variable {x : Fin 7 → V} {S : Finset (Fin 64)} {p o b : Fin 64} {flat flow : Bool}

theorem Live.edge (w : Live x S) (h : p ∈ S) : ‖row x p‖^2 = 1 :=
  (sub_eq_zero.mp ((w.exactMask p).mpr h)).symm

theorem Live.spare (w : Live x S) (h : p ∉ S) : ‖row x p‖^2 < 1 := by
  have hr := ((Transport.exact_iff_strict w.cap S).mp w.exactMask).2 p h
  exact sub_pos.mp hr

theorem Live.face (w : Live x S) (h : Base S) :
    Plane (x 0) (x 1+x 2) (x 3+x 4) (x 5+x 6) := by
  obtain ⟨h3,h12,h15,h48,h51,h60,h0⟩ := h
  refine ⟨w.pos 0,triple _ _ _ ?_ ?_ ?_ ?_,triple _ _ _ ?_ ?_ ?_ ?_,
    triple _ _ _ ?_ ?_ ?_ ?_,?_⟩
  · rw [show (x 1+x 2)+((x 3+x 4)-(x 5+x 6))+x 0 = row x 3 by rw [value3]; abel]
    exact w.edge h3
  · rw [show (x 1+x 2)+((x 3+x 4)-(x 5+x 6))-x 0 = -row x 60 by rw [value60]; abel,norm_neg]
    exact w.edge h60
  · rw [show -(x 1+x 2)+((x 3+x 4)-(x 5+x 6))+x 0 = row x 51 by rw [value51]; abel]
    exact w.edge h51
  · rw [show -(x 1+x 2)+((x 3+x 4)-(x 5+x 6))-x 0 = -row x 12 by rw [value12]; abel,norm_neg]
    exact w.edge h12
  · rw [show (x 3+x 4)+((x 1+x 2)-(x 5+x 6))+x 0 = row x 3 by rw [value3]; abel]
    exact w.edge h3
  · rw [show (x 3+x 4)+((x 1+x 2)-(x 5+x 6))-x 0 = -row x 60 by rw [value60]; abel,norm_neg]
    exact w.edge h60
  · rw [show -(x 3+x 4)+((x 1+x 2)-(x 5+x 6))+x 0 = row x 15 by rw [value15]; abel]
    exact w.edge h15
  · rw [show -(x 3+x 4)+((x 1+x 2)-(x 5+x 6))-x 0 = -row x 48 by rw [value48]; abel,norm_neg]
    exact w.edge h48
  · rw [show (x 5+x 6)+((x 1+x 2)-(x 3+x 4))+x 0 = row x 12 by rw [value12]; abel]
    exact w.edge h12
  · rw [show (x 5+x 6)+((x 1+x 2)-(x 3+x 4))-x 0 = -row x 51 by rw [value51]; abel,norm_neg]
    exact w.edge h51
  · rw [show -(x 5+x 6)+((x 1+x 2)-(x 3+x 4))+x 0 = row x 15 by rw [value15]; abel]
    exact w.edge h15
  · rw [show -(x 5+x 6)+((x 1+x 2)-(x 3+x 4))-x 0 = -row x 48 by rw [value48]; abel,norm_neg]
    exact w.edge h48
  · rw [← value0]
    exact w.spare h0

theorem Live.single (w : Live x S) (h : Choice S p o b flat) {D C : V}
    (ht : row x p = D+C+x 0) (hb : row x b = -(D+C-x 0))
    (ho : row x o = D-C+x 0) : Hit (x 0) D C flat := by
  obtain ⟨hp,hn,hr⟩ := h
  refine ⟨by rw [← ht]; exact w.edge hp,?_,?_⟩
  · have hh := w.spare hn
    rw [hb,norm_neg] at hh
    exact hh
  · rw [← ho]
    cases flat <;> simp only [Bool.false_eq_true,if_false,if_true] at hr ⊢
    · exact w.spare hr
    · exact w.edge hr

structure Ready (x : Fin 7 → V) (p : Fin 64) (flow : Bool) (L M : V) : Prop where
  pos : ∀ i, 0 < ‖x i‖
  plane : Plane (x 0) (x 1+x 2) (x 3+x 4) (x 5+x 6)
  left : Hit (x 0) (x 1-x 2) L (!flow)
  triL : Tri (x 1+x 2) L (x 0)
  marked : Hit (x 0) (x 3-x 4) M false
  triM : Tri (x 3+x 4) M (x 0)
  right : Hit (x 0) (x 5-x 6) (-((x 1+x 2)-(x 3+x 4))) flow
  first : normal x 3 p = (x 3-x 4) + M + x 0

theorem Live.extract (w : Live x S) (h : Profile S p flow) :
    ∃ L M, Ready x p flow L M := by
  obtain ⟨ht,hl,hm,hr⟩ := h
  have t := w.face ht
  obtain ⟨L,hL,tL⟩ : ∃ L, Hit (x 0) (x 1-x 2) L (!flow) ∧ Tri (x 1+x 2) L (x 0) := by
    rcases hl with ht|ht
    · refine ⟨(x 3+x 4)-(x 5+x 6),w.single ht ?_ ?_ ?_,t.left⟩ <;>
        simp only [value19,value44,value28] <;> abel
    · refine ⟨-((x 3+x 4)-(x 5+x 6)),w.single ht ?_ ?_ ?_,reversed t.left⟩ <;>
        simp only [value28,value35,value19] <;> abel
  obtain ⟨M,hM,tM,hm'⟩ : ∃ M, Hit (x 0) (x 3-x 4) M false ∧
      Tri (x 3+x 4) M (x 0) ∧ normal x 3 p = (x 3-x 4) + M + x 0 := by
    rcases hm with ⟨rfl,ht⟩|⟨rfl,ht⟩
    · refine ⟨(x 1+x 2)-(x 5+x 6),w.single ht ?_ ?_ ?_,t.marked,?_⟩ <;>
        simp only [value7,value56,value52,oriented7] <;> abel
    · refine ⟨-((x 1+x 2)-(x 5+x 6)),w.single ht ?_ ?_ ?_,reversed t.marked,?_⟩ <;>
        simp only [value52,value11,value7,oriented52] <;> abel
  refine ⟨L,M,w.pos,t,hL,tL,hM,tM,w.single hr ?_ ?_ ?_,hm'⟩ <;>
    simp only [value49,value14,value13] <;> abel

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
