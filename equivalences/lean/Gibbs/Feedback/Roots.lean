import Gibbs.Feedback.Series
import Gibbs.Skew.Pair
import Gibbs.Interfaces.Trace
import Gibbs.Recovery.Canonical

/-! # Square-root coordinates and strictness of the two branches -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
local instance : CStarAlgebra (Op μ) where

def root (A : Op μ) := CFC.sqrt A

lemma root_psd (A : Op μ) : (root A).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

lemma root_star (A : Op μ) : (root A)ᴴ = root A :=
  (root_psd A).isHermitian.eq

lemma square (p : A.PosSemidef) : root A * root A = A :=
  CFC.sqrt_mul_sqrt_self A p.nonneg

lemma invertible (p : A.PosDef) : IsUnit (root A) :=
  isUnit_of_mul_isUnit_right (show IsUnit (root A * root A) by rw [square p.posSemidef]; exact p.isUnit)

lemma root_eval (ρ : State μ) : root ρ.mat = ρ.eval Real.sqrt := by
  apply (CFC.sqrt_eq_iff _ _ ρ.psd.nonneg ?_).mpr ρ.sqrt_square
  rw [ρ.eval_eq,nonneg_iff_posSemidef]
  exact CkgGap.hermFn_posSemidef _ fun _ => Real.sqrt_nonneg _

theorem strict [Nonempty μ] (p : A.PosSemidef) (q : (1 - A).PosDef) : ‖A‖ < 1 := by
  refine lt_of_le_of_ne ((psd_norm_mono p q.posSemidef).trans norm_one.le) ?_
  intro e
  have h := CStarAlgebra.norm_mem_spectrum_of_nonneg p.nonneg
  rw [spectrum.mem_iff,e,map_one] at h
  exact h q.isUnit

lemma factor (p : A.PosDef) (q : C.PosDef) :
    ∃ V, V * root C = root A ∧ IsUnit V := by
  obtain ⟨R,r⟩ := (invertible q).exists_left_inv
  have u : IsUnit R := isUnit_of_mul_isUnit_left (show IsUnit (R * root C) by rw [r]; exact isUnit_one)
  exact ⟨root A * R,by rw [mul_assoc,r,mul_one],(invertible p).mul u⟩

lemma branch (w : IsUnit W) : (Wᴴ*W).PosDef :=
  (posSemidef_conjTranspose_mul_self W).posDef_iff_isUnit.mpr (w.star.mul w)

end Gibbs.Feedback
