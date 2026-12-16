import Gibbs.Flux.Drift

/-! # A scalar entropy balance for one continuous family of jumps -/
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

def current (Y : Matrix μ κ ℂ) (D R : Op μ) :=
    pair (R*Y) (R*(D*Y)) - pair (R*Y) (D*(R*Y))

def change (J : ℝ → Op μ) (A D : Op μ) :=
  (∫ u, (J u)ᴴ * D * J u) - A*D - D*Aᴴ

structure Seed (J : ℝ → Op μ) (A : Op μ) : Prop where
  integrable : ∀ D, Integrable (fun u => (J u)ᴴ * D * J u)
  gram : A + Aᴴ = ∫ u, (J u)ᴴ * J u

variable {J : ℝ → Op μ}

omit [DecidableEq κ] in
theorem Seed.balance (m : Seed J A) (Y : Matrix μ κ ℂ) (h : D.IsHermitian) :
    Integrable (fun u => current Y D (J u)) ∧
    -sample Y Y (change J A D) =
      (∫ u, current Y D (J u)) + pair ((Aᴴ-A)*Y) (D*Y) := by
  have g : Integrable (fun u => (J u)ᴴ * J u) := by
    simpa only [Matrix.mul_one] using m.integrable 1
  have w := m.integrable D
  have i := (sample Y (D*Y)).integrable_comp g
  have k := (sample Y Y).integrable_comp w
  have e : (fun u => current Y D (J u)) =
      (fun u => sample Y (D*Y) ((J u)ᴴ*J u) - sample Y Y ((J u)ᴴ*D*J u)) := by
    funext u
    rw [current,test_gain,test_gram]
  rw [e]
  refine ⟨i.sub k,?_⟩
  rw [change,split h,m.gram,integral_sub i k]
  rw [(sample Y (D*Y)).integral_comp_comm g,(sample Y Y).integral_comp_comm w]


end Gibbs.Flux
