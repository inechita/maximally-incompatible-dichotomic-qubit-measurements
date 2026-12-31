import QubitMeasurements.Seven.SplitFrameTest
import QubitMeasurements.Seven.Literal

/-! Rigidity on the sixteen-contact face. Extra ties are allowed. The thirteen-contact cone is used only through its closed face theorem. The face includes all sixteen reference pairs. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

open Interpolation
open SplitFrame (slot rays place0133)

def face : Finset (Fin 64) := {1,3,7,23,31,32,33,35,48,50,51,55,56,58,62,63}
def key : ℕ := 615305063778353427

def canonical : Place :=
  ⟨⟨![3,0,5,1,6,2,4], ![1,3,5,0,6,2,4], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![-1,1,1,1,1,1,-1]⟩

def physical : Place :=
  ⟨⟨![5,0,3,1,4,2,6], ![1,3,5,2,4,0,6], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,1,1,1,-1,1,1]⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem key_binding : Transport.mask canonical.σ canonical.d face = unpack key := by
  decide +kernel

theorem cube_binding : ∀ t : Fin 64,
    t ∈ Transport.mask physical.σ physical.d face ↔ energy (Slack.word t) = 27 := by
  decide +kernel

theorem nested : retained 2 857621 ⊆ face := by decide +kernel

theorem sixteen : face.card = 16 ∧ (unpack key).card = 16 := by decide +kernel

/-- Membership is required only in the forward direction. -/
def TightOn (x : Fin 7 → V3) (S : Finset (Fin 64)) : Prop :=
  ∀ t ∈ S, Slack.deficit x t = 0

structure Input (x : Fin 7 → V3) : Prop where
  cap : maxSignedSum x ≤ 1
  tight : TightOn x face

structure Expansion (x : Fin 7 → V3) (w : Fin 9 → ℝ) : Prop extends Input x where
  pos : ∀ a, 0 ≤ w a
  slack : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
    8 * ∑ a, w a * (rays a s : ℝ)

theorem Input.hit (h : Input x) {q : Fin 64} (hq : q ∈ face) :
    ‖row x q‖^2 = 1 := (sub_eq_zero.mp (h.tight q hq)).symm

theorem Input.expand (h : Input x) : ∃ w, Expansion x w := by
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0133.family place0133 h.cap
    (fun t ht => h.tight t (nested ht))
  have hx : Transport.switch place0133.σ place0133.d x = x := by
    funext i
    change (1 : ℤˣ) • x i = x i
    exact one_smul _ _
  refine ⟨fun a => c (slot a) / 8,h,fun a => div_nonneg (hp (slot a)) (by norm_num),?_⟩
  intro s
  have he := hs s
  rw [hx] at he
  rw [he,← Equiv.sum_comp slot,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [rays]
  ring

theorem pattern_separation (h : Input x) : ¬ SplitFrame.Input x := by
  intro e
  exact (e.miss (q := 3) (by decide +kernel)).ne (h.hit (by decide +kernel))

end

end QubitSettings.Seven.Census.CubeWinner
