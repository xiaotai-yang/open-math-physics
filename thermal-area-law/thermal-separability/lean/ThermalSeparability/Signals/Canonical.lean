import ThermalSeparability.Signals.Comparison
import ThermalSeparability.Columns.Readout

/-! A reset consists of a matrix on the physical system composed
with matrix units on the end. The column isometry condition reduces
to a single partial trace. -/
noncomputable section
namespace ThermalSeparability.Signals
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Columns Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X] [DecidableEq Y]

variable {ρ : State (B × A)} {M : Op (B × A)}

def reset (M : Op (B × A)) (i : A × A) := M * sndOp B A (Matrix.single i.1 i.2 1)
def exactMap (ρ : State (B × A)) := ρ.eval sqrt * fstOp B A (invRoot (left ρ))

def Creates (ρ : State X) (j : Op A →⋆ₐ[ℂ] Op X) (F : A × A → Op X) :=
  ∀ a d : A, ∑ b, F (a,b)*ρ.mat*(F (d,b))ᴴ =
    ρ.eval sqrt * j (Matrix.single a d 1) * ρ.eval sqrt

theorem reset_entry (M : Op (B × A)) (a b : A) (x y : B × A) :
    reset M (a,b) x y = if b=y.2 then M x (y.1,a) else 0 := by
  simp [reset,snd_eq,kroneckerMap_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    one_apply,single_apply,ite_and,mul_ite]

theorem block_inner (M : Op (B × A)) (c b : A) :
    ∑ a, (reset M (a,c))ᴴ * reset M (a,b) =
      matPtrace2 (Mᴴ*M) ⊗ₖ Matrix.single c b 1 := by
  ext x y : 1
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,reset_entry,kroneckerMap_apply,
    single_apply,matPtrace2]
  by_cases e : c = x.2 <;> by_cases k : b = y.2 <;> simp [e,k]

theorem block_full (M : Op (B × A)) : (col (reset M))ᴴ * col (reset M) =
    fstOp B A (matPtrace2 (Mᴴ*M)) := by
  rw [col_cross,Fintype.sum_prod_type,sum_comm]
  simp_rw [block_inner]
  rw [fst_eq]
  ext x y : 1
  simp [Matrix.sum_apply,kroneckerMap_apply,one_apply,single_apply,ite_and,mul_ite]

theorem iso (h : matPtrace2 (Mᴴ * M) = 1) : Iso (reset M) := by rw [Iso,block_full,h,map_one]

theorem emits (h : matPtrace2 (Mᴴ*M) = 1) : Emits (sndOp B A) (reset M) := by
  intro c b
  rw [block_inner,h,snd_eq]

theorem exact_iso (h : ρ.Faithful) : Iso (reset (exactMap ρ)) := by
  apply iso
  rw [exactMap,conjTranspose_mul,root_star,←Matrix.mul_assoc,Matrix.mul_assoc _ (ρ.eval sqrt) (ρ.eval sqrt),
    root_sq,←embed_star,invRoot_star,ptr2_right,ptr2_left,←left_mat,invRoot_cancel (faithful_left h)]

theorem sum_units (ρ : State (B × A)) (a d : A) :
    ∑ b, sndOp B A (Matrix.single a b 1) * ρ.mat * (sndOp B A (Matrix.single d b 1))ᴴ =
    (left ρ).mat ⊗ₖ Matrix.single a d 1 := by
  ext x y : 1
  rw [left_mat,kroneckerMap_apply,Matrix.sum_apply]
  simp [snd_eq,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,single_apply,one_apply,ite_and,mul_ite,ite_mul,matPtrace2,apply_ite (starRingEnd ℂ)]
  split_ifs <;> try simp_all

theorem creates (h : ρ.Faithful) : Creates ρ (sndOp B A) (reset (exactMap ρ)) := by
  intro a d
  have e (b : A) :
      reset (exactMap ρ) (a,b)*ρ.mat*(reset (exactMap ρ) (d,b))ᴴ =
      exactMap ρ * (sndOp B A (Matrix.single a b 1)*ρ.mat*(sndOp B A (Matrix.single d b 1))ᴴ)
        * (exactMap ρ)ᴴ := by simp only [reset,conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [e]
  rw [←Matrix.sum_mul,←Matrix.mul_sum,sum_units,exactMap,conjTranspose_mul,
    ←embed_star,invRoot_star,root_star,fst_eq,Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _),
    ←mul_kronecker_mul,one_mul,←Matrix.mul_assoc _ (_ ⊗ₖ _) (ρ.eval sqrt),
    Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _),←mul_kronecker_mul,invRoot_cancel (faithful_left h),
    mul_one,snd_eq]

theorem stationary (h : ρ.Faithful) : Stationary ρ (reset (exactMap ρ)) := by
  rw [Columns.Stationary,Fintype.sum_prod_type]
  have e' := creates h
  unfold Creates at e'
  simp_rw [e']
  have e : ∑ a : A, Matrix.single a a (1:ℂ) = 1 := by
    ext i j : 1
    simp [Matrix.sum_apply,single_apply,one_apply,ite_and]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,← map_sum,e,map_one,mul_one,root_sq]

theorem reset_size (ρ : State (B × A)) (M : Op (B × A)) :
    Columns.size ρ (reset M) = matHsNorm (M * fstOp B A ((left ρ).eval sqrt)) := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  change Columns.size ρ (reset M)^2 = _
  rw [size_sq,block_full,mean_fst,matHsNorm_sq,matHsNormSq,matInner,conjTranspose_mul,
    ←embed_star,root_star,←Matrix.mul_assoc,Matrix.mul_assoc _ Mᴴ M,trace_mul_cycle,
    ← map_mul,root_sq,State.mean,left_mat]
  exact congrArg Complex.re (by
    rw [trace_mul_comm _ (matPtrace2 _),← trace_mul_matKron_left,trace_mul_comm];rfl)

theorem reset_error (hp : ρ.Faithful) (M : Op (B × A)) :
    Columns.size ρ (reset (exactMap ρ)-reset M) =
    matHsNorm (ρ.eval sqrt - M*fstOp B A ((left ρ).eval sqrt)) := by
  have e : reset (exactMap ρ) - reset M = reset (exactMap ρ-M) := by
    funext i;rw [Pi.sub_apply,reset,reset,reset,Matrix.sub_mul]
  rw [e,reset_size,Matrix.sub_mul,exactMap,Matrix.mul_assoc,←map_mul,
    invRoot,←cp_half (left ρ),cp_mul,neg_add_cancel,cp_full _ (faithful_left hp),map_one,mul_one]

end ThermalSeparability.Signals
