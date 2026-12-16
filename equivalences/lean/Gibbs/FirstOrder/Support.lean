import Gibbs.FirstOrder.Auxiliary

/-! # Transport an identity valid on the auxiliary support -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FirstOrder
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
open LocalError FilteredList
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
  {P Q : Matrix ν ξ ℂ} {D E V : Op ν}

def extend (e : Op ι →⋆ₐ[ℂ] Op μ) (κ : Type) [Fintype κ] [DecidableEq κ] :=
  tensorOp e (StarAlgHom.id ℂ (Op κ))

lemma extend_tensor (e : Op ι →⋆ₐ[ℂ] Op μ) (A : Op ι) (S : Op κ) :
    extend e κ (A ⊗ₖ S) = e A ⊗ₖ S := tensor_test _ _ _ _

lemma extend_left (e : Op ι →⋆ₐ[ℂ] Op μ) (A : Op ι) :
    extend e κ (leftOp ι κ A) = leftOp μ κ (e A) := extend_tensor _ _ _

omit [DecidableEq ξ] [Fintype ξ] in
lemma support {ρ : State κ} {Z W : Op (ι × κ)}
    (e : Op ι →⋆ₐ[ℂ] Op μ) (h : Alignment.Pure ρ)
    (a : ∀ A : Op ι, Z*(A ⊗ₖ ρ.mat) = W*(A ⊗ₖ ρ.mat)) (P : Matrix μ ξ ℂ) :
    extend e κ Z * (P ⊗ₖ ρ.mat) = extend e κ W * (P ⊗ₖ ρ.mat) := by
  have k := congrArg (extend e κ) (a 1)
  rw [map_mul,map_mul,extend_tensor,map_one] at k
  have r : ((1:Op μ) ⊗ₖ ρ.mat)*(P ⊗ₖ ρ.mat) = P ⊗ₖ ρ.mat := by
    rw [←mul_kronecker_mul,h.idempotent,Matrix.one_mul]
  have b := congrArg (fun M => M*(P ⊗ₖ ρ.mat)) k
  dsimp only at b
  rwa [Matrix.mul_assoc,Matrix.mul_assoc,r] at b

end Gibbs.FirstOrder
