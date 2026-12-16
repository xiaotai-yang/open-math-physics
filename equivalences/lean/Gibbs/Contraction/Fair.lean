import Gibbs.Contraction.Joint
import Gibbs.Conditioning.Exterior

/-! # Interpolating two arbitrary boundary conditions with a fair flag -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
namespace Flag
variable {H : Sample d} {D : Energy (H.Space × Bath m)} {u : S ⊆ H.sites}

def place (u : S ⊆ H.sites)
    (p : Agrees u (total H.sites H.D) (leftOp H.Space (Bath m)) D.mat) :
    Exterior H.sites S :=
  ⟨m,D.mat - leftOp H.Space (Bath m) (total H.sites H.D),
    D.hermitian.sub (embed_hermitian _ H.herm.total),fun _ => p⟩

lemma place_mat (p : Agrees u (total H.sites H.D) (leftOp H.Space (Bath m)) D.mat) :
    ((place u p).energy H.energy).mat = D.mat := by
  rw [Exterior.energy_mat,H.energy_mat]
  change leftOp H.Space (Bath m) (total H.sites H.D) +
    (D.mat - leftOp H.Space (Bath m) (total H.sites H.D)) = _
  abel

theorem fair (u : S ⊆ H.sites) (B C : Exterior H.sites S) :
    ∃ (E : Exterior H.sites S) (U : Op (Bath E.m)),
      let Z := (1 : Op H.Space) ⊗ₖ U
      let ρ := (E.energy H.energy).gibbs
      Z.IsHermitian ∧ ‖Z‖ ≤ 1 ∧ ρ.mean Z = 0 ∧ ∀ X : Op H.Space,
        ρ.mean (Z * leftOp H.Space (Bath E.m) X) = (B.value H.energy X - C.value H.energy X)/2 := by
  let t := splitBath B.m C.m
  let K := B.energy H.energy
  let L := C.energy H.energy
  let W := joint t K L
  have q : Agrees u (total H.sites H.D) (leftOp H.Space (Bath (B.m+(C.m+1)))) W.mat :=
    fun A => joint_comm t K L (B.agrees u A) (C.agrees u A)
  refine ⟨place u q,marker t,register_hermitian t,register_bound t,?_,?_⟩
  · refine (W.mean_eq_of_mat_eq (place_mat q) _).trans ?_
    have a := joint_sign t K L 1
    rw [map_one,map_one,map_one,mul_one,State.mean_one,State.mean_one,sub_self,zero_div] at a
    exact a
  · intro X
    refine (W.mean_eq_of_mat_eq (place_mat q) _).trans ?_
    exact joint_sign t K L X

end Flag
end Contraction
end Gibbs
