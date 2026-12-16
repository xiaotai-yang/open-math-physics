import Gibbs.Idle.Restriction

/-! # A passed pure marginal fixes every joint moment with a spectator -/
noncomputable section
open Finset Real MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Idle
open Alignment Purity CompactChange Double CkgGap Layer
variable {d n : ℕ} {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {C P A : Op μ} {W : Op (μ × μ)} {S : State μ}
  {z y : K.sites} {j : Axis} {t : ℝ} {ρ : State (H.Space × κ)} {σ : State κ}
  {R : State (Block K × κ)} {Ξ : ℝ → State (Block K × κ)}
  {Λ : Region n} {x : Λ}
open Rotation
open Register Remote Recovery
variable {I : Region n} {e : I ⊆ K.sites} {V : Op (Block K)} {v : V ∈ unitary _}

variable {f : Op ι →⋆ₐ[ℂ] Op μ} {τ : State ι}

lemma captured (p : Alignment.Pure τ) (g : ∀ A, S.mean (f A) = τ.mean A) :
    f τ.mat * S.mat = S.mat := by
  have a := weight_zero (S:=S) ((Contract.proj p).embed f).other (by
    rw [wt,State.mean_diff,State.mean_one,g,Contract.support_mean p,sub_self,Complex.zero_re])
  rw [Matrix.sub_mul,Matrix.one_mul] at a
  exact (sub_eq_zero.mp a).symm

lemma restrict_pure {O : Op μ} {T : State (μ × κ)} (p : Projection O)
    (e : leftOp μ κ O * T.mat = T.mat) (A : Op μ) (B : Op κ) :
    T.mean (A ⊗ₖ B) = T.mean ((O * A * O) ⊗ₖ B) := by
  let U := leftOp μ κ O
  have l : T.mat * U = T.mat := by
    have m := congrArg Matrix.conjTranspose e
    rw [conjTranspose_mul,T.psd.isHermitian.eq,(p.embed _).herm.eq] at m
    exact m
  have m : (O*A*O) ⊗ₖ B = U * (A ⊗ₖ B) * U := by
    rw [show U = O ⊗ₖ (1 : Op κ) from rfl,←mul_kronecker_mul,←mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
  rw [m,State.mean,State.mean,←Matrix.mul_assoc _ _ U,trace_mul_comm _ U,
    ←Matrix.mul_assoc U,e,←Matrix.mul_assoc,l]

lemma factor {T : State (μ × κ)} (p : Alignment.Pure τ)
    (e : leftOp μ κ (f τ.mat) * T.mat = T.mat) (m : T.Marginal σ)
    (A : Op ι) (B : Op κ) : T.mean (f A ⊗ₖ B) = τ.mean A * σ.mean B := by
  have l := restrict_pure ((Contract.proj p).embed f) e
  have q := l 1 B
  rw [Matrix.mul_one,((Contract.proj p).embed f).sq,m B] at q
  rw [l,←map_mul,←map_mul,p.collapse,map_smul,smul_kronecker,State.mean_smul,←q]


end Gibbs.Idle
