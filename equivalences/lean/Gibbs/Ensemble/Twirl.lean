import Gibbs.Ensemble.Orbit

/-! # Entropy lost to averaging over unitaries with arbitrary column partners -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Ensemble
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

variable {ρ σ : State μ} {a₀ : ι → ℝ} {P : ι → Op μ} {R₀ : ι → Op κ}

def price (D : Op μ) (N : Op κ) (Y : Matrix μ κ ℂ)
    (a₀ : ι → ℝ) (P : ι → Op μ) (R₀ : ι → Op κ) :=
  let Z := fun i => displacement (P i) (R₀ i) Y
  3*allowance Y D Z + 12*∑ i, a₀ i * matHsNorm (act (root D N) (Z i))^2

omit [DecidableEq ι] in
theorem twirl (v : ρ.mat = Y*Yᴴ) (p : ρ.mat.PosDef) (e : ρ.mat ≤ D) (h : Yᴴ*Y ≤ N)
    (u : ∀ i, P i ∈ unitary _) (w : ∀ i, R₀ i ∈ unitary _)
    (k : ∀ i, 0 ≤ a₀ i) (l : ∑ i, a₀ i = 1)
    (b : σ.mat = average a₀ fun i => P i * ρ.mat * (P i)ᴴ) :
    ρ.negEntropy - σ.negEntropy ≤ price D N Y a₀ P R₀ := by
  let Z := fun i => displacement (P i) (R₀ i) Y
  have d (i : ι) : (Y+Z i)*(Y+Z i)ᴴ = P i * ρ.mat * (P i)ᴴ := by
    rw [v]; exact displaced (w i) _ _
  have a (i : ι) : (P i * ρ.mat * (P i)ᴴ).PosDef := unitary_pos p (u i)
  have f : σ.mat.PosDef := by rw [b]; exact faithful a k l
  have g := information (Y:=Y) (D:=D) (v ▸ p) (v ▸ e) h Z (fun i => by rw [d];exact a i) k l
  have j (i : ι) := orbit p (u i)
  simp only [d,j,←Finset.sum_mul,l,one_mul,←b,state f] at g
  exact g

end Gibbs.Ensemble
