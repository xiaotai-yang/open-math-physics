import Gibbs.Probe.Detection

/-! # A local projection may be inserted on either side of the auxiliary state -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Probe
open Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement Insertion Triple
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q H : Op μ} {ξ : State ι} {Y : Op (μ × μ)}
  {X U V : Op ((μ × μ) × ι)} {a b c δ ε K J γ θ : ℝ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W Z : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {M : Sample d} {V₀ : Interaction d}
  {w : Vacuum (D.pair G)} {U₀ : Op (D.V Λ × G.V Λ)}

lemma fixed (H : Op μ) (h : U ∈ unitary _) {Q : Op ι}
    (p : Q*ξ.mat = ξ.mat) (q : ξ.mat*Q = ξ.mat) (X : Op ((μ × μ) × ι)) :
    let R := pull h (rightOp _ _ Q)
    test H ξ h (X*R) = test H ξ h X ∧ test H ξ h (R*X) = test H ξ h X := by
  dsimp only
  simp only [evaluate,map_mul,turn_pull,right_test]
  constructor
  · rw [←Matrix.mul_assoc,trace_mul_cycle,←mul_kronecker_mul,one_mul,p]
  · rw [←Matrix.mul_assoc,←mul_kronecker_mul,mul_one,q]

lemma prepares (w : Vacuum D) {U₁ : Op (D.V Λ)} (h : U₁ ∈ unitary (Op (D.V Λ))) (i : I ⊆ Λ) :
    let X := Rotation.act U₁ (pass w Λ I)
    let ξ := (w.state Λ).conjBy h
    X * ξ.mat = ξ.mat ∧ ξ.mat * X = ξ.mat := by
  have x : ((w.state Λ).conjBy h).mat = Rotation.act U₁ (w.state Λ).mat :=
    State.eval_conjBy h id
  dsimp only
  rw [x,←act_prod h,←act_prod h,←pass_whole,pass_mul,pass_mul,
    union_eq_right.mpr i,union_eq_left.mpr i]
  exact ⟨rfl,rfl⟩

end Gibbs.Probe
