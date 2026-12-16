import Gibbs.Sandwich.Source

/-! # Both summands kill the reference separately -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Sandwich
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}
open Interchange CompactChange
variable {w : Vacuum (D.pair G)} {ψ : State (D.V Λ)} {τ : State (G.V Λ)}


variable {W : Op (D.V Λ × G.V Λ)}
variable {W₁ : Op (D.V Λ × G.V Λ)}


lemma fail_zero (v : Vacuum G) (j : x ∈ Λ) :
    miss v Λ {x} * (v.state Λ).mat = 0 := by
  rw [miss_at v (singleton_subset_iff.mpr j),failOn,Matrix.sub_mul,one_mul,keeps,sub_self]

lemma test_zero (f : Direct.Frame w W ψ τ C c) (j : x ∈ Λ) :
    test w W x * source w ψ.mat = 0 := by
  have k := preserves_reference f.unit f.out
  have h : rightOp (D.V Λ) ((D.pair G).V Λ) (miss w Λ {x}) *
      (ψ.mat ⊗ₖ (w.state Λ).mat) = 0 := by
    rw [right_test,←mul_kronecker_mul,one_mul,fail_zero w j,kronecker_zero]
  unfold test gate source
  erw [←k,←act_prod (unit f.unit),h,act,Matrix.mul_zero,Matrix.zero_mul]
  rfl

lemma error_zero (f : Direct.Frame w W ψ τ C c) (j : x ∈ Λ) (s : ℕ)
    (k : O.PosSemidef) (q : 0 ≤ b) (y : O * ψ.mat = 0) :
    error w W x s (Resolvent.low O b) * source w ψ.mat = 0 := by
  have h := identity w W x s k q ψ.mat
  dsimp only at h
  rw [test_zero f j,Matrix.mul_assoc _ (main D G Λ O),source_l,y] at h
  have u : source w (0 : Op (D.V Λ)) = 0 := zero_kronecker _
  rwa [u,mul_zero,add_zero,eq_comm] at h

end Gibbs.Sandwich
