import Gibbs.Flux.Rate

/-! # Exact entropy production of one physical seed expressed in an arbitrary amplitude -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Flux
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
open FirstOrder
variable {d : ℕ} {H₀ : Sample d} {ρ : State (H₀.Space × κ)} {τ : State κ} {ν : Type}
  [Fintype ν] [DecidableEq ν] {P : Matrix (H₀.Space × κ) (H₀.Space × ν) ℂ}
open Synthesis
def skew (F : Energy ι) (A : Op ι) :=
  (driftOp F A)ᴴ - driftOp F A

def localRate (H : Sample d) (Y : Matrix (H.Space × κ) (H.Space × ν) ℂ)
    (A : Op H.Space) (u : ℝ) :=
  current (vec Y) (testOp (spinField H κ) Y) (jump H.energy A (place H.Space κ ν) u)

def rotation (H : Sample d) (Y : Matrix (H.Space × κ) (H.Space × ν) ℂ)
    (A : Op H.Space) :=
  Skew.work H (leftOp H.Space κ) (leftOp H.Space ν) Y (skew H.energy A)

theorem single (v : ρ.mat = P*Pᴴ) (p : ρ.Faithful) (q : τ.Faithful)
    {A : Op H₀.Space} (j : A.IsHermitian) :
    Integrable (localRate H₀ P A) ∧
    Production.rate (amplify (CKG.single H₀.energy A) κ) (H₀.target.prod τ) ρ =
      2 * ((∫ u, localRate H₀ P A u) + rotation H₀ P A) := by
  have l : (P*Pᴴ).PosDef := v ▸ faithful p
  have m := herm (spinField_hermitian H₀ κ) l
  obtain ⟨i,t⟩ := (seed H₀.energy j (place H₀.Space κ ν)).balance (vec P) m
  refine ⟨i,?_⟩
  rw [testOp,physical _ j] at t
  rw [evaluated v p q (CKG.single_unital _ _),neg_mul,←mul_neg,t,
      rotation,Skew.work,skew,map_sub,embed_star]
  rw [←testOp,applied]
  rfl


end Gibbs.Flux
