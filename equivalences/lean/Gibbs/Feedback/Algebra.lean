import Gibbs.Feedback.Action

/-! # A single inverse works for every right hand side -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Feedback
open Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ : Region d} {x y z : Site d}
  {D : Layout d} {a b c u : ℝ}
  {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

theorem solve {B : Kernel ι μ} (h : Function.Injective (stepMap B)) :
    ∃ C : Kernel ι μ, C = diag ι μ + mul B C ∧
      ∀ Y : ι → Op μ, action C (stepMap B Y) = Y := by
  have t := LinearMap.injective_iff_surjective.mp h
  choose c hc using fun j : ι => t (fun i => diag ι μ i j)
  let C : Kernel ι μ := fun i j => c j i
  have e : C = diag ι μ + mul B C := by
    funext i j
    exact sub_eq_iff_eq_add.mp (congrFun (hc j) i)
  refine ⟨C,e,fun Y => h ?_⟩
  let Z := stepMap B Y
  have g := congrArg (fun M => action M Z) e
  dsimp only at g
  rw [linear,unit,composed] at g
  exact sub_eq_iff_eq_add.mpr g

end Gibbs.Feedback
