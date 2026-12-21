import ThermalSeparability.Small.Rotate

/-! Reshape the square root across the middle cut. Multiplication on
the left becomes a physical operation. Multiplication on the right
becomes a mirror operation with the transpose reversed. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Locality Analysis
open Bridge
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R r : ℕ} {Λ : Box D d} {A G C : Λ.Region} {b L T t ξ : ℝ}
  {ρ : State Λ.Config} (g : C ⊆ G)

def pack (M : Op Λ.Config) :
    Matrix (Λ.Basis Gᶜ × Λ.Basis Gᶜ) (Λ.Basis C × Λ.Basis (G \ C) × Λ.Basis G) ℂ :=
  Matrix.of fun x y => M (Λ.split G ((labels g y).1,x.1)) (Λ.split G ((labels g y).2,x.2))

theorem packed (ρ : State Λ.Config) : pack g (ρ.eval sqrt) = vector ρ g := rfl

theorem pack_hs (M : Op Λ.Config) : matHsNorm (pack g M) = matHsNorm M := by
  let e := (weave (Λ.Basis G) (Λ.Basis Gᶜ) (Λ.Basis G) (Λ.Basis Gᶜ)).trans
    ((Λ.split G).prodCongr (Λ.split G))
  unfold matHsNorm
  rw [matHsNormSq_eq_sum,matHsNormSq_eq_sum]
  congr 1
  rw [sum_comm]
  let k := ((labels g).prodCongr (Equiv.refl (Λ.Basis Gᶜ × Λ.Basis Gᶜ))).trans e
  have a := k.sum_comp fun p => ‖M p.1 p.2‖^2
  conv_lhs at a => rw [Fintype.sum_prod_type]
  conv_rhs at a => rw [Fintype.sum_prod_type]
  exact a

def front : Op (Λ.Basis G) →⋆ₐ[ℂ] Op (Λ.Basis C × Λ.Basis (G \ C) × Λ.Basis G) :=
  (renameOp (labels g)).comp (fstOp _ _)
def back : Op (Λ.Basis G) →⋆ₐ[ℂ] Op (Λ.Basis C × Λ.Basis (G \ C) × Λ.Basis G) :=
  (renameOp (labels g)).comp (sndOp _ _)

theorem front_apply (Q : Op (Λ.Basis G)) (i j : Λ.Basis G) (x y : Λ.Basis Gᶜ) :
    Λ.alg G Q (Λ.split G (i,x)) (Λ.split G (j,y)) = Q i j * (1:Op (Λ.Basis Gᶜ)) x y :=
  congrArg (fun X => X (i,x) (j,y)) (first_in G Q)

theorem pack_front (M : Op Λ.Config) (Q : Op (Λ.Basis G)) :
    pack g (Λ.alg G Q * M) = pack g M * (front g Q)ᵀ := by
  ext ⟨p,q⟩ y : 1
  obtain ⟨⟨i,j⟩,rfl⟩ := (labels g).symm.surjective y
  rw [pack,of_apply,Matrix.mul_apply,Matrix.mul_apply,←Equiv.sum_comp (Λ.split G),
    ←Equiv.sum_comp (labels g).symm]
  simp [pack,front,front_apply,renameOp,fst_eq,kroneckerMap_apply,
    Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem pack_back (M : Op Λ.Config) (Q : Op (Λ.Basis G)) :
    pack g (M * Λ.alg G Q) = pack g M * back g Q := by
  ext ⟨p,q⟩ y : 1
  obtain ⟨⟨i,j⟩,rfl⟩ := (labels g).symm.surjective y
  rw [pack,of_apply,Matrix.mul_apply,Matrix.mul_apply,←Equiv.sum_comp (Λ.split G),
    ←Equiv.sum_comp (labels g).symm]
  simp [pack,back,front_apply,renameOp,snd_eq,kroneckerMap_apply,
    Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite]

def localOp : Op (Λ.Basis C) →⋆ₐ[ℂ] Op (Λ.Basis G) :=
  includeAt (Signals.part g)

theorem local_eq (M : Op (Λ.Basis C)) :
    Λ.alg C M = Λ.alg G (localOp g M) := included g M

theorem flat (Q : Op (Λ.Basis C)) :
    front g (localOp g Q) = fstOp _ _ Q := by
  ext ⟨a,x,u⟩ ⟨b,y,v⟩ : 1
  change ((Q ⊗ₖ (1 : Op (Λ.Basis (G \ C)))).submatrix (Signals.part g).symm
      (Signals.part g).symm ⊗ₖ (1:Op (Λ.Basis G)))
    (Signals.part g (a,x),u) (Signals.part g (b,y),v) = _
  simp [fst_eq,kroneckerMap_apply,Matrix.one_apply,ite_and,mul_ite]
  split_ifs <;> rfl

end ThermalSeparability.Small
