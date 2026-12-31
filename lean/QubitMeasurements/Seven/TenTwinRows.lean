import QubitMeasurements.Seven.TenTwinGeometry
import QubitMeasurements.Seven.TenPrice

/-! Six axial and angular derivative equations on each side of a double split. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Twin

open Thirteen.A4 (row)
open ContactRank (contacts exact_contacts)
local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1000000

def localSet : Finset (Fin 64) := {0,1,4,5,12,21,28,29,30,31,32,62}

structure Rows (x : Fin 7 → V) (a z b c y k w : V) : Prop where
  r0 : row x 0 = a+b+w
  r1 : row x 1 = a+b-w
  r4 : row x 4 = c-k+w
  r5 : row x 5 = c-k-w
  r12 : row x 12 = y+w-k
  r21 : row x 21 = -(y+w+k)
  r28 : row x 28 = -(c+k-w)
  r29 : row x 29 = -(c+k+w)
  r30 : row x 30 = a-b+w
  r31 : row x 31 = a-b-w
  r32 : row x 32 = z+w+b
  r62 : row x 62 = z+w-b

set_option maxHeartbeats 3000000 in
theorem rows (x : Fin 7 → V) :
    Rows x (x 0+x 1) (x 0-x 1) (x 2+x 3+x 4+x 5)
      (x 2+x 3) (x 2-x 3) (-(x 0+x 1)+x 4-x 5) (x 6) := by
  constructor
  · have h : Slack.word 0 = ![1,1,1,1,1,1,1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel
  · have h : Slack.word 1 = ![1,1,1,1,1,1,-1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel
  · have h : Slack.word 4 = ![1,1,1,1,-1,1,1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel
  · have h : Slack.word 5 = ![1,1,1,1,-1,1,-1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel
  · have h : Slack.word 12 = ![1,1,1,-1,-1,1,1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel
  · have h : Slack.word 21 = ![1,1,-1,1,-1,1,-1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel
  · have h : Slack.word 28 = ![1,1,-1,-1,-1,1,1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel
  · have h : Slack.word 29 = ![1,1,-1,-1,-1,1,-1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel
  · have h : Slack.word 30 = ![1,1,-1,-1,-1,-1,1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel
  · have h : Slack.word 31 = ![1,1,-1,-1,-1,-1,-1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel
  · have h : Slack.word 32 = ![1,-1,1,1,1,1,1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel
  · have h : Slack.word 62 = ![1,-1,-1,-1,-1,-1,1] := by decide
    simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

noncomputable def split (d e p q u v l : V) : Fin 7 → V :=
  ![(2:ℝ)⁻¹ • (d+e), (2:ℝ)⁻¹ • (d-e), (2:ℝ)⁻¹ • (p+q), (2:ℝ)⁻¹ • (p-q), u,v,l]

theorem split_rows (d e p q u v l : V) :
    Rows (split d e p q u v l) d e (p+u+v) p q (-d+u-v) l := by
  let s := split d e p q u v l
  have A : s 0 + s 1 = d := by
    change (2:ℝ)⁻¹ • (d+e) + (2:ℝ)⁻¹ • (d-e) = d
    module
  have Z : s 0 - s 1 = e := by
    change (2:ℝ)⁻¹ • (d+e) - (2:ℝ)⁻¹ • (d-e) = e
    module
  have C : s 2 + s 3 = p := by
    change (2:ℝ)⁻¹ • (p+q) + (2:ℝ)⁻¹ • (p-q) = p
    module
  have Y : s 2 - s 3 = q := by
    change (2:ℝ)⁻¹ • (p+q) - (2:ℝ)⁻¹ • (p-q) = q
    module
  have h := rows s
  rw [A,Z,C,Y] at h
  exact h

theorem all_rows {x v : Fin 7 → V} {a z b c y k w d e j p q i l : V} {r : ℝ}
    (he : Transport.Exact x localSet)
    (hx : Rows x a z b c y k w) (hv : Rows v d e j p q i l)
    (h : Rates a z b w d e j l r) (H : Rates c y k w p q i l r) :
    ∀ t ∈ contacts x, ⟪row x t,row v t⟫ = r := by
  intro t ht
  have hm := (he t).mp ((exact_contacts x t).mpr ht)
  simp only [localSet, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [hx.r0, hv.r0]
    exact h.pp
  · rw [hx.r1, hv.r1]
    exact h.pm
  · rw [hx.r4, hv.r4]
    exact H.mp
  · rw [hx.r5, hv.r5]
    exact H.mm
  · rw [hx.r12, hv.r12]
    exact H.em
  · rw [hx.r21, hv.r21, inner_neg_left, inner_neg_right, neg_neg]
    exact H.ep
  · rw [hx.r28, hv.r28, inner_neg_left, inner_neg_right, neg_neg]
    exact H.pm
  · rw [hx.r29, hv.r29, inner_neg_left, inner_neg_right, neg_neg]
    exact H.pp
  · rw [hx.r30, hv.r30]
    exact h.mp
  · rw [hx.r31, hv.r31]
    exact h.mm
  · rw [hx.r32, hv.r32]
    exact h.ep
  · rw [hx.r62, hv.r62]
    exact h.em

/-- Equal lengths on each side leave one linear charge per side. -/
theorem split_sum {x y : V} (hx : 0 < ‖x‖) (hy : ‖x‖ = ‖y‖) (d e : V) :
    ⟪x,(2:ℝ)⁻¹ • (d+e)⟫ / ‖x‖ + ⟪y,(2:ℝ)⁻¹ • (d-e)⟫ / ‖y‖ =
    (⟪x+y,d⟫+⟪x-y,e⟫) / (‖x‖+‖y‖) := by
  rw [← hy, real_inner_smul_right, real_inner_smul_right,
    inner_add_right, inner_sub_right, inner_add_left, inner_sub_left, ← two_mul]
  field_simp
  ring

def Stationary (a z b c y k w B D : V) (f m L : ℝ) : Prop :=
  ∀ d e p q u v l : V, ∀ r : ℝ,
    Rates a z b w d e (p+u+v) l r →
    Rates c y k w p q (-d+u-v) l r →
    (⟪a,d⟫+⟪z,e⟫)/f + (⟪c,p⟫+⟪y,q⟫)/m + ⟪B,u⟫/‖B‖ + ⟪D,v⟫/‖D‖ +
      ⟪w,l⟫/‖w‖ = r*L

theorem stationary {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (ho : normSum x = R 7) (he : Transport.Exact x localSet)
    (ha : ‖x 0‖ = ‖x 1‖) (hb : ‖x 2‖ = ‖x 3‖) :
    Stationary (x 0+x 1) (x 0-x 1) (x 2+x 3+x 4+x 5)
      (x 2+x 3) (x 2-x 3) (-(x 0+x 1)+x 4-x 5) (x 6) (x 4) (x 5)
      (‖x 0‖+‖x 1‖) (‖x 2‖+‖x 3‖) (normSum x) := by
  intro d e p q u v l r h H
  have R₀ := rate_constant hc ho _ r (all_rows he (rows x) (split_rows d e p q u v l) h H)
  have hn := nonzero_of_optimal hc ho
  rw [← split_sum (norm_pos_iff.mpr (hn 0)) ha,← split_sum (norm_pos_iff.mpr (hn 2)) hb]
  rw [← R₀]
  simp only [price,Fin.sum_univ_seven,add_assoc]; rfl

end QubitSettings.Seven.Census.Deletion.Ten.Twin
