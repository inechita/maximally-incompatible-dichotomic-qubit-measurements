import QubitMeasurements.Seven.ChamberMapGeneric

/-! Signed relabeling of normals and strict probes. Actions push old column indices to new ones. Signs are integer units. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

open Transport (perm raw mask)
open Slack (word)

variable {x y : Cols} {S : Finset (Fin 64)}
variable {σ : Equiv.Perm (Fin 7)} {d : Fin 7 → ℤˣ}

def Relabel (x y : Cols) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) : Prop :=
  ∀ i, y (σ i) = d i • x i

theorem det_units (a b c : ℤˣ) (x y z : E) :
    det (a • x) (b • y) (c • z) = ((a : ℤ) : ℝ) * ((b : ℤ) : ℝ) *
      ((c : ℤ) : ℝ) * det x y z := by
  simp only [Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,det_smul]

theorem Relabel.generic (h : Relabel x y σ d) (hx : Generic x) : Generic y := by
  intro i j k
  obtain ⟨i,rfl⟩ := σ.surjective i
  obtain ⟨j,rfl⟩ := σ.surjective j
  obtain ⟨k,rfl⟩ := σ.surjective k
  simp only [h i,h j,h k,det_units,ne_eq,Equiv.apply_eq_iff_eq]
  intro hij hik hjk
  have hh : ∀ r : ℤˣ, ((r : ℤ) : ℝ) ≠ 0 := fun r => by exact_mod_cast r.ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hh _) (hh _)) (hh _)) (hx i j k hij hik hjk)

theorem simultaneous (a : ℤˣ) (u v : E) : ⟪a • u,a • v⟫ = ⟪u,v⟫ := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp [Units.smul_def]

theorem Relabel.holds (h : Relabel x y σ d) (hs : Holds x S) :
    Holds y (mask σ d S) := by
  intro s
  obtain ⟨t,rfl⟩ := (perm σ d).surjective s
  intro ht
  obtain ⟨u,hu⟩ := hs t ((Transport.mem_mask σ d S t).mp ht)
  refine ⟨(raw σ d t 0)⁻¹ • u,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := σ.surjective j
  change 0 < ⟪word (Transport.move σ d t) (σ i) • y (σ i),(raw σ d t 0)⁻¹ • u⟫
  rw [Transport.word_move,h i,mul_smul,simultaneous,mul_smul]
  have hd : d i • d i • x i = x i := by
    rcases Int.units_eq_one_or (d i) with e | e <;> simp [e,Units.smul_def]
  rw [hd]
  exact hu i

theorem mask_comp (σ τ : Equiv.Perm (Fin 7)) (d e : Fin 7 → ℤˣ) (S : Finset (Fin 64)) :
    mask τ e (mask σ d S) = mask (σ.trans τ) (fun i => d i * e (σ i)) S := by
  let f := fun i => d i * e (σ i)
  have comp (t : Fin 64) : perm τ e (perm σ d t) = perm (σ.trans τ) f t := by
    change Transport.encode (raw τ e (Transport.move σ d t)) = _
    refine Eq.trans ?_ (Transport.encode_scale (raw σ d t 0)⁻¹ (raw (σ.trans τ) f t))
    apply congrArg Transport.encode
    funext j
    obtain ⟨i,rfl⟩ := (σ.trans τ).surjective j
    change word (Transport.move σ d t) (τ.symm (τ (σ i))) * e (τ.symm (τ (σ i))) = _
    rw [τ.symm_apply_apply,Transport.word_move]
    simp only [raw,Equiv.symm_apply_apply,f,mul_assoc]
  ext j
  obtain ⟨t,rfl⟩ := (perm (σ.trans τ) f).surjective j
  rw [Transport.mem_mask, ← comp,Transport.mem_mask,Transport.mem_mask]

end QubitSettings.Seven.Census.Arrangement
