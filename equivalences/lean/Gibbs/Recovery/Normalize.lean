import Gibbs.Recovery.Tilt

/-!
# The main recovery amplitude

Any relation satisfied by the source vector is satisfied by a
dominated vector. This implies exact commutation with the kept
algebra, although the recovery error need only be small.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

def Dominated (f : Op κ →⋆ₐ[ℂ] Op μ) (j : Op ι →⋆ₐ[ℂ] Op κ)
    (X : Op μ) (S : Op κ) : Prop :=
  ∀ L : Op (κ × ι),
    let Y := act f (f.comp j) L X
    let Z := act (StarAlgHom.id ℂ (Op κ)) j L S
    trace (Yᴴ*Y) ≤ trace (Zᴴ*Z)

variable {f : Op κ →⋆ₐ[ℂ] Op μ} {j : Op ι →⋆ₐ[ℂ] Op κ}
  {X Y W : Op μ} {σ : State κ}
variable {S : Op κ}

lemma Dominated.left (d : Dominated f j X S) (A : Op κ) :
    trace ((f A * X)ᴴ * (f A * X)) ≤ trace ((A * S)ᴴ * (A * S)) := by
  have k := d (A ⊗ₖ (1 : Op ι))
  simp only [act_tensor,transpose_one,map_one,mul_one] at k
  exact k

lemma Dominated.relation (d : Dominated f j X S) {A : Op κ} {B : Op ι}
    (e : A * S = S * j B) : f A * X = X * f (j B) := by
  have k := d (A ⊗ₖ (1 : Op ι) - (1 : Op κ) ⊗ₖ Bᵀ)
  simp only [act_sub,act_tensor,transpose_one,transpose_transpose,map_one,mul_one,
    one_mul,StarAlgHom.comp_apply] at k
  have v : (StarAlgHom.id ℂ (Op κ)) A * S = S * j B := e
  rw [v,sub_self,conjTranspose_zero,zero_mul,trace_zero] at k
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp
    (le_antisymm k (posSemidef_conjTranspose_mul_self _).trace_nonneg))

def Unchanged (f : Op κ →⋆ₐ[ℂ] Op μ) (j : Op ι →⋆ₐ[ℂ] Op κ) (W : Op μ) : Prop :=
  ∀ A, Commute W (f (j A))

lemma Dominated.normalize (d : Dominated f j X S) {T : Op κ}
    (s : T*S = 1) (t : S*T = 1) :
    Unchanged f j (f T * X) ∧ f S * (f T * X) = X ∧
    ∀ A, trace ((f A * (f T * X))ᴴ * (f A * (f T * X))) ≤ trace (Aᴴ*A) := by
  refine ⟨fun B => ?_,by rw [← Matrix.mul_assoc,← map_mul,t,map_one,one_mul],fun A => ?_⟩
  · have k := d.relation (B := B) (A := S * j B * T) (by rw [Matrix.mul_assoc,s,mul_one])
    rw [map_mul,map_mul] at k
    rw [Commute,SemiconjBy,Matrix.mul_assoc,← k]
    simp only [← Matrix.mul_assoc,← map_mul,s,one_mul]
  · have k := d.left (A*T)
    rw [map_mul,Matrix.mul_assoc,Matrix.mul_assoc A T,s,mul_one] at k
    exact k

lemma inverse_root (h : σ.Faithful) :
    ∃ T, T * σ.eval Real.sqrt = 1 ∧ σ.eval Real.sqrt * T = 1 := by
  refine ⟨σ.spectrumLog.power (-(1/2)),?_⟩
  rw [← State.log_half h, Energy.power_mul,Energy.power_mul,neg_add_cancel,add_neg_cancel,
    Energy.power_zero]
  exact ⟨rfl,rfl⟩

end Gibbs.Recovery
