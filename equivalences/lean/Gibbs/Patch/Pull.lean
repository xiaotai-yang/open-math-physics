import Gibbs.Patch.Trace

/-! # Pulling a test through a unitary and ignoring the second replica -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ : State μ} {δ : ℝ} {U V : Op μ}

lemma pulls_commute (u : U ∈ unitary (Op μ)) {Y Z P : Op μ}
    (k : U * Y = Z * U) (h : Commute P Z) : Commute (Uᴴ * P * U) Y := by
  have l : Uᴴ * Z = Y * Uᴴ := by
    have a : U * Uᴴ = 1 := u.2
    have b : Uᴴ * U = 1 := u.1
    have t := congrArg (fun X => Uᴴ * X * Uᴴ) k
    simp only [← Matrix.mul_assoc,b,one_mul] at t
    rw [Matrix.mul_assoc _ U,a,mul_one] at t
    exact t.symm
  rw [Commute,SemiconjBy,Matrix.mul_assoc _ U,k,← Matrix.mul_assoc,
    Matrix.mul_assoc Uᴴ P,h.eq,← Matrix.mul_assoc,l]
  simp only [Matrix.mul_assoc]

def applyGate (τ : State κ) {V : Op (μ × κ)} (v : V ∈ unitary (Op (μ × κ)))
    (ρ : State μ) := ((ρ.prod τ).conjBy v).onAlgebra (leftOp μ κ)

def Pulled (τ : State κ) (V : Op (μ × κ)) (X A : Op μ) :=
  Slice τ (Vᴴ * leftOp μ κ X * V) A

variable {τ : State κ} {V : Op (μ × κ)} {X A : Op μ}

lemma pull_exists (τ : State κ) (V : Op (μ × κ)) (X : Op μ) :
    ∃ A, Pulled τ V X A := take_slice τ _

lemma Pulled.mean (k : Pulled τ V X A) (v : V ∈ unitary (Op (μ × κ))) (ρ : State μ) :
    ρ.mean A = (applyGate τ v ρ).mean X := by
  rw [applyGate,State.onAlgebra_mean,state_mean,Slice.mean k]

lemma Pulled.bounds (k : Pulled τ V X A) (v : V ∈ unitary (Op (μ × κ))) (h : X.IsHermitian) :
    A.IsHermitian ∧ ‖A‖ ≤ ‖X‖ := by
  have x : (Vᴴ * leftOp μ κ X * V).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      (embed_hermitian _ h).eq,Matrix.mul_assoc]
  refine ⟨Slice.herm k x,(Slice.bound k x).trans ?_⟩
  rw [CStarRing.norm_mul_mem_unitary _ v,CStarRing.norm_mem_unitary_mul _
    (show Vᴴ ∈ unitary (Op (μ × κ)) from Unitary.star_mem v)]
  exact embed_norm _ _

lemma Pulled.commutes (k : Pulled τ V X A) (v : V ∈ unitary (Op (μ × κ)))
    {Y : Op μ} {Z : Op (μ × κ)} (e : V * leftOp μ κ Y = Z * V)
    (h : Commute (leftOp μ κ X) Z) : Commute A Y :=
  Slice.commutes k (pulls_commute v e h)

end Patch
end Gibbs
