import Gibbs.Recovery.Defect
import Gibbs.Recovery.Distance

/-!
# A recovery channel specified by two operators

States are mapped by X ↦ W† f(X) W + V† f(X) V. The inclusion f
places the input algebra inside the larger output algebra. Commutation
with the kept subsystem j expresses that the map acts on its complement.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

structure Channel (j : Op ι →⋆ₐ[ℂ] Op κ) (f : Op κ →⋆ₐ[ℂ] Op μ) where
  W : Op μ
  V : Op μ
  first : Unchanged f j W
  second : Unchanged f j V
  law : ∀ A, trace (Wᴴ * f A * W + Vᴴ * f A * V) = trace A

namespace Channel
variable {f : Op κ →⋆ₐ[ℂ] Op μ} {j : Op ι →⋆ₐ[ℂ] Op κ}
  {X Y W : Op μ} {σ : State κ}
variable (P : Channel j f)

def map : Op κ →ₗ[ℂ] Op μ where
  toFun := fun A => P.Wᴴ * f A * P.W + P.Vᴴ * f A * P.V
  map_add' := by
    intro A B
    simp only [map_add,Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' := by
    intro z A
    simp only [map_smul,Matrix.mul_smul,Matrix.smul_mul,smul_add,RingHom.id_apply]

lemma formula (A : Op κ) :
    P.map A = P.Wᴴ * f A * P.W + P.Vᴴ * f A * P.V := rfl

lemma trace_map (A : Op κ) : trace (P.map A) = trace A := P.law A

lemma embed_positive {A : Op κ} (f : Op κ →⋆ₐ[ℂ] Op μ) (h : A.PosSemidef) :
    (f A).PosSemidef := by
  obtain ⟨R,rfl⟩ := CKG.psd_factor h
  rw [map_mul,embed_star]
  exact posSemidef_conjTranspose_mul_self _

lemma positive {A : Op κ} (h : A.PosSemidef) : (P.map A).PosSemidef :=
  ((embed_positive f h).conjTranspose_mul_mul_same P.W).add
    ((embed_positive f h).conjTranspose_mul_mul_same P.V)

lemma left (A : Op ι) (B : Op κ) : P.map (j A * B) = f (j A) * P.map B := by
  rw [formula,formula,map_mul,← Matrix.mul_assoc,← Matrix.mul_assoc P.Vᴴ,
    (P.first.star A).eq,(P.second.star A).eq,Matrix.mul_add]
  simp only [Matrix.mul_assoc]

lemma right (B : Op κ) (A : Op ι) : P.map (B * j A) = P.map B * f (j A) := by
  rw [formula,formula,map_mul,Matrix.add_mul]
  simp only [Matrix.mul_assoc,(P.first A).eq,(P.second A).eq]

lemma preserves (B : Op κ) (A : Op ι) :
    trace (P.map B * f (j A)) = trace (B * j A) := by rw [← right,trace_map]

def send (σ : State κ) : State μ :=
  State.ofMatrix (P.map σ.mat) (P.positive σ.psd) (by rw [trace_map,σ.trace_mat])

lemma sent (σ : State κ) : (P.send σ).mat = P.map σ.mat := State.ofMatrix_mat _ _ _

lemma retained (σ : State κ) (A : Op ι) :
    (P.send σ).mean (f (j A)) = σ.mean (j A) := by
  rw [State.mean,sent,preserves]
  rfl

end Channel
end Gibbs.Recovery
