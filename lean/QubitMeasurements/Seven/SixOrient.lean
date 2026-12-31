import QubitMeasurements.Seven.SixMixed

/-!
# The two sign cubes in the six-contact argument

Orient the anchor at all plus, place the pair first, and put the
independent flip third. Both frame proofs use the original retained
slacks. In particular the restricted cube has its own certificate.
-/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Cone Interpolation

structure Place where
  σ : Equiv.Perm (Fin 7)
  d : Fin 7 → ℤˣ

def index (p : Place) (s : Fin 7 → ℤˣ) : Fin 64 :=
  Transport.encode (fun i => s (p.σ.symm i) * p.d (p.σ.symm i))

def split (s : Fin 6 → ℤˣ) : Fin 7 → ℤˣ := ![s 0,-s 0,s 1,s 2,s 3,s 4,s 5]

noncomputable def merge (z : Fin 7 → V3) : Fin 6 → V3 :=
  ![z 0 - z 1,z 2,z 3,z 4,z 5,z 6]

def marks (a b d : ℤˣ) : Fin 7 → ℤˣ := ![a,b,d,1,1,1,1]

def Six (z : Fin 7 → V3) : Prop :=
  ∀ a b d : ℤˣ, a = 1 ∨ b = 1 → ‖∑ i, marks a b d i • z i‖ ^ 2 = 1

def Anchors (p : Place) (s : Finset (Fin 64)) : Prop :=
  ∀ a b d : ℤˣ, a = 1 ∨ b = 1 → index p (marks a b d) ∈ s

instance (p : Place) (s : Finset (Fin 64)) : Decidable (Anchors p s) := by
  unfold Anchors; infer_instance

theorem eval_index (p : Place) (x : Fin 7 → V3) (s : Fin 7 → ℤˣ) :
    1 - ‖∑ i, s i • Transport.switch p.σ p.d x i‖ ^ 2 = Slack.deficit x (index p s) := by
  let g := fun i => s (p.σ.symm i) * p.d (p.σ.symm i)
  have h : (∑ i, s i • Transport.switch p.σ p.d x i) = ∑ i, g i • x i := by
    rw [← Equiv.sum_comp p.σ (fun i => g i • x i)]
    simp only [g, Equiv.symm_apply_apply, Transport.switch, mul_smul]
  rw [h]
  change _ = Slack.deficit x (Transport.encode g)
  unfold Slack.deficit
  simp only [Transport.word_encode, mul_smul, ← Finset.smul_sum, norm_units_zsmul]

theorem merge_eq (z : Fin 7 → V3) (s : Fin 6 → ℤˣ) :
    (∑ i, s i • merge z i) = ∑ i, split s i • z i := by
  simp [merge, split, Fin.sum_univ_succ, Units.smul_def, sub_eq_add_neg, add_assoc]

variable {r m : ℕ} {a : Fin 11}

def ray (f : Family r a m) (p : Place) (i : Fin r) (s : Fin 7 → ℤˣ) : ℤ :=
  Thirteen.digit (f.slack i) (index p s)

theorem on_face (f : Family r a m) (p : Place) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : ∀ t ∈ retained a m, Slack.deficit x t = 0) :
    ∃ c : Fin r → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ s : Fin 7 → ℤˣ,
      1 - ‖∑ i, s i • Transport.switch p.σ p.d x i‖ ^ 2 = ∑ i, c i * (ray f p i s : ℝ) := by
  have hx : Feasible (sectionSpace a m) Finset.univ (Slack.deficit x) := by
    refine ⟨mem_section.mpr ⟨interpolate_deficit a x, he⟩, fun t _ => ?_⟩
    have h := maxSignedSum_le_iff.mp hc (Slack.word t)
    unfold Slack.deficit
    nlinarith [norm_nonneg (∑ i, Slack.word t i • x i)]
  obtain ⟨c,hp,eq⟩ := f.spans _ hx
  have hg : GramExpansion x f.family c := gram_expansion eq
  refine ⟨fun i => c (f.points i),
    fun i => hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), fun s => ?_⟩
  rw [eval_index, hg.slack, Family.family, Finset.sum_image f.injective.injOn]
  simp only [Family.points, point, ray, Int.cast_natCast]

structure Input (z : Fin 7 → V3) : Prop where
  cap : maxSignedSum z ≤ 1
  contact : Six z
  full : Bound z
  short : Bound (merge z)

theorem assemble (f : Family r a m) (p : Place)
    (A : Fin r → Form 7) (B : Fin r → Form 6)
    (hp : Anchors p (retained a m)) (ha : ∀ i, Fits (A i) (ray f p i))
    (hb : ∀ i, Fits (B i) (fun s => ray f p i (split s)))
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : ∀ t ∈ retained a m, Slack.deficit x t = 0) :
    Input (Transport.switch p.σ p.d x) := by
  obtain ⟨c,hc',hs⟩ := on_face f p hc he
  refine ⟨?_, ?_, from_slack _ A _ c ha hc' hs, from_slack _ B _ c hb hc' ?_⟩
  · rwa [(Transport.switch_related p.σ p.d x).cap]
  · intro u v d h
    exact (sub_eq_zero.mp ((eval_index p x _).trans (he _ (hp u v d h)))).symm
  · intro s
    rw [merge_eq]
    exact hs _

end QubitSettings.Seven.Census.Thirteen.SixContacts
