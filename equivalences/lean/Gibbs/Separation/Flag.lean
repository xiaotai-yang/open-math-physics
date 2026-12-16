import Gibbs.Separation.Smooth

/-! # Recording both branches of the Gibbs state and the marker -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Separation
open Contraction Recovery Planar
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ : ℝ}

/-- Half of the sum and half of the difference are recorded simultaneously. -/
def Pair (τ : State κ) (Z : Op κ) (f : Op μ →⋆ₐ[ℂ] Op κ) (ν ρ : State μ) : Prop :=
  (∀ X, τ.mean (f X) = (ν.mean X + ρ.mean X)/2) ∧
  (∀ X, τ.mean (Z * f X) = τ.mean (f X) - ρ.mean X)

def changed (H : Sample d) (B : Exterior H.sites S) :=
  (B.energy H.energy).gibbs.onAlgebra (leftOp H.Space (Bath B.m))

@[simp] lemma changed_mean (H : Sample d) (B : Exterior H.sites S) (X : Op H.Space) :
    (changed H B).mean X = B.value H.energy X := State.onAlgebra_mean _ _ _

open Contraction.Flag in
lemma branches (u : S ⊆ H.sites) (B : Exterior H.sites S) :
    ∃ (E : Exterior H.sites S) (V : Op (Bath E.m)),
      let Z := (1 : Op H.Space) ⊗ₖ V
      Z.IsHermitian ∧ ‖Z‖ ≤ 1 ∧ Pair (E.energy H.energy).gibbs Z
        (leftOp H.Space (Bath E.m)) (changed H B) H.target := by
  let C := Exterior.none H.sites S 0
  let t := splitBath B.m C.m
  let K := B.energy H.energy
  let L := C.energy H.energy
  let W := joint t K L
  have q : Agrees u (total H.sites H.D) (leftOp H.Space (Bath (B.m+(C.m+1)))) W.mat :=
    fun A => joint_comm t K L (B.agrees u A) (C.agrees u A)
  refine ⟨place u q,marker t,register_hermitian t,register_bound t,?_,?_⟩
  · intro X
    refine (W.mean_eq_of_mat_eq (place_mat q) _).trans ((joint_mean t K L X).trans ?_)
    change (B.value H.energy X + C.value H.energy X) / 2 = _
    rw [changed_mean,Exterior.none_value]
    rfl
  · intro X
    refine (W.mean_eq_of_mat_eq (place_mat q) _).trans ((joint_sign t K L X).trans ?_)
    have m : ((place u q).energy H.energy).gibbs.mean
        (leftOp H.Space (Bath (place u q).m) X) = (B.value H.energy X + C.value H.energy X)/2 :=
      (W.mean_eq_of_mat_eq (place_mat q) _).trans (joint_mean t K L X)
    rw [m]
    change (B.value H.energy X - C.value H.energy X)/2 =
      (B.value H.energy X + C.value H.energy X)/2 - H.target.mean X
    rw [Exterior.none_value]
    unfold Sample.target
    ring

end Gibbs.Separation
