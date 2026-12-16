import Gibbs.Synthesis.Integral

/-! # The same finite factors work for all linear images of a jump -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Synthesis
open Alignment CkgGap Double Production Binning CKG
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {a : ι → ℝ} {R : Op ι} {D : Energy μ} {P : Op μ} {V : ι → Op μ}

structure Frame (D : Energy μ) where
  R : Op (μ × μ)
  gram : kernel D.freq = Rᴴ * R

def frame (D : Energy μ) : Frame D :=
  ⟨_,(kernel_factor D.freq).choose_spec⟩

def Frame.list (b : Frame D) (P : Op μ) (k : μ × μ) :=
  combine (fun i => D.piece i P) (b.R k)

omit [Fintype μ] [Fintype κ] [DecidableEq κ] [DecidableEq μ] in
lemma map_combine (f : Op μ →ₗ[ℂ] Op κ) (V : ι → Op μ) (z : ι → ℂ) :
    f (combine V z) = combine (fun i => f (V i)) z := by
  simp only [combine,map_sum,map_smul]

theorem Frame.polar (b : Frame D) (P : Op μ) (f g : Op μ →ₗ[ℂ] Op κ) (X : Op κ) :
    Integrable (fun u => (f (Rows.jump D P u))ᴴ * X * g (Rows.jump D P u)) ∧
    (∫ u, (f (Rows.jump D P u))ᴴ * X * g (Rows.jump D P u)) =
      ∑ k, (f (b.list P k))ᴴ * X * g (b.list P k) := by
  have e (u : ℝ) : Rows.jump D P u =
      combine (fun i => D.piece i P) (coeffs D.freq u) := Parent.jump_sum D P u
  simp only [e,list,map_combine]
  exact ⟨finite D.freq (fun i => f (D.piece i P)) (fun i => g (D.piece i P)) X,
    (integral D.freq _ _ X).trans (discrete b.gram _ _ X).symm⟩

end Gibbs.Synthesis
