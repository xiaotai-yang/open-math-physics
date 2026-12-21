import JointAreaLaws.Stitch.Purify

/-! Tensoring and applying isometries to the exterior variables. This lets both ends be compressed without changing the expectations being tested. -/
noncomputable section
namespace JointAreaLaws.Stitch
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B X Y T V W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def interchange (A B X Y : Type) : (A × B) × (X × Y) ≃ (A × X) × (B × Y) :=
  Equiv.prodProdProdComm _ _ _ _

def move (A X T : Type) : (A × X) × T ≃ (A × T) × X :=
  (prodAssoc _ _ _).trans ((prodCongr (Equiv.refl _) (prodComm _ _)).trans (prodAssoc _ _ _).symm)

theorem left_factor (P : Op A) (Q : Op T) (X : Type) [Fintype X] [DecidableEq X] :
    onFactor (move A X T) (P ⊗ₖ Q) = (P ⊗ₖ (1:Op X)) ⊗ₖ Q := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  exact mul_right_comm (P a c) (Q i j) ((1:Op X) b d)

namespace Lift
variable (U : Lift V A X) (J : Lift W B Y)

def pair : Lift (V × W) (A × B) (X × Y) where
  J := (U.J ⊗ₖ J.J).submatrix (interchange A B X Y) id
  iso := by
    rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id,
      conjTranspose_kronecker,← mul_kronecker_mul,U.iso,J.iso,one_kronecker_one]

omit [DecidableEq A] [DecidableEq B] in
theorem pair_pull (P : Op A) (Q : Op B) :
    (U.pair J).pull (P ⊗ₖ Q) = U.pull P ⊗ₖ J.pull Q := by
  let e := interchange A B X Y
  let M := (P ⊗ₖ (1:Op X)) ⊗ₖ (Q ⊗ₖ (1:Op Y))
  have he : (P ⊗ₖ Q) ⊗ₖ (1:Op (X × Y)) = M.submatrix e e := by
    rw [← one_kronecker_one (m := X) (n := Y)]
    ext ⟨⟨a,b⟩,x,y⟩ ⟨⟨c,d⟩,s,t⟩
    exact mul_mul_mul_comm (P a c) (Q b d) ((1:Op X) x s) ((1:Op Y) y t)
  rw [pull,he]
  change ((U.J ⊗ₖ J.J).submatrix e id)ᴴ * M.submatrix e e *
    (U.J ⊗ₖ J.J).submatrix e id = _
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]
  unfold M;rw [conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul];rfl

def withTail (M : Op (A × T)) :=
  (U.J ⊗ₖ (1:Op T))ᴴ * onFactor (move A X T) M * (U.J ⊗ₖ (1:Op T))

theorem tensor (P : Op A) (Q : Op T) :
    U.withTail (P ⊗ₖ Q) = U.pull P ⊗ₖ Q := by
  rw [withTail,left_factor,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    ← mul_kronecker_mul,one_mul,mul_one];rfl

theorem sum {I : Type} [Fintype I] (f : I → Op (A × T)) :
    U.withTail (∑ i,f i) = ∑ i,U.withTail (f i) := by
  simp only [withTail,map_sum,Matrix.mul_sum,Matrix.sum_mul]

theorem add (M N : Op (A × T)) : U.withTail (M+N) = U.withTail M + U.withTail N := by
  simp only [withTail,map_add,Matrix.mul_add,Matrix.add_mul]

theorem star {M : Op (A × T)} (h : M.IsHermitian) : (U.withTail M).IsHermitian := by
  exact isHermitian_conjTranspose_mul_mul _ (embed_hermitian (onFactor _) h)

theorem nonneg {M : Op (A × T)} (h : 0 ≤ M) : 0 ≤ U.withTail M :=
  ((onFactor_psd _ h.posSemidef).conjTranspose_mul_mul_same _).nonneg

theorem test {ρ : State (A × T)} {τ : State T} {U : Lift T A X}
    (h : Recovered ρ τ U) (M : Op (A × T)) :
    form (U.withTail M) (vector τ) = (ρ.mean M).re := by
  obtain ⟨P,Q,hm,_⟩ := schmidt_decomposition M
  rw [hm,U.sum,form_sum]
  unfold Recovered at h
  simp only [tensor,h]
  simp only [State.mean,Matrix.mul_sum,trace_sum,Complex.re_sum]

end Lift

end JointAreaLaws.Stitch
