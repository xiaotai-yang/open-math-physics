import Gibbs.Recovery.Levels

/-!
# Tensor products inside a larger matrix algebra

Commuting subsystem inclusions determine a joint inclusion. We prove
its laws on elementary tensors, which additively span the full space.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

@[elab_as_elim]
lemma tensor_induction {P : Op (ι × κ) → Prop} (A : Op (ι × κ))
    (zero : P 0) (add : ∀ A B, P A → P B → P (A+B))
    (tensor : ∀ X : Op ι, ∀ Y : Op κ, P (X ⊗ₖ Y)) : P A := by
  rw [matrix_eq_sum_single A]
  refine sum_induction _ P add zero (fun i _ => sum_induction _ P add zero (fun j _ => ?_))
  simpa only [single_kronecker_single, mul_one] using
    tensor (Matrix.single i.1 j.1 (A i j)) (Matrix.single i.2 j.2 1)

variable (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op κ →⋆ₐ[ℂ] Op μ)

def Together := ∀ X Y, Commute (f X) (g Y)

def coupled (A : Op (ι × κ)) : Op μ :=
  ∑ i, ∑ j, f (blockMap i j A) * g (Matrix.single i j 1)

lemma coupled_tensor (X : Op ι) (Y : Op κ) :
    coupled f g (X ⊗ₖ Y) = f X * g Y := by
  conv => rhs; rw [matrix_eq_sum_single Y]
  simp only [coupled,blockMap_tensor,map_smul,Matrix.smul_mul,map_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_smul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

lemma coupled_add (A B : Op (ι × κ)) :
    coupled f g (A+B) = coupled f g A + coupled f g B := by
  simp only [coupled,map_add,Matrix.add_mul,Finset.sum_add_distrib]

lemma coupled_zero : coupled f g 0 = 0 := by simp [coupled]

lemma coupled_smul (z : ℂ) (A : Op (ι × κ)) :
    coupled f g (z • A) = z • coupled f g A := by
  simp only [coupled,map_smul,Matrix.smul_mul,Finset.smul_sum]

variable {f g}

lemma Together.coupled_mul (h : Together f g) (A B : Op (ι × κ)) :
    coupled f g (A*B) = coupled f g A * coupled f g B := by
  induction A using tensor_induction with
  | zero => rw [zero_mul,coupled_zero,zero_mul]
  | add X Y i j => rw [Matrix.add_mul,coupled_add,coupled_add,i,j,Matrix.add_mul]
  | tensor X Y =>
    induction B using tensor_induction with
    | zero => rw [mul_zero,coupled_zero,mul_zero]
    | add Z W i j => rw [Matrix.mul_add,coupled_add,coupled_add,i,j,Matrix.mul_add]
    | tensor V W =>
      rw [← mul_kronecker_mul,coupled_tensor,coupled_tensor,coupled_tensor,map_mul,map_mul,
        Matrix.mul_assoc,← Matrix.mul_assoc (f V),(h V Y).eq]
      simp only [Matrix.mul_assoc]

lemma Together.coupled_star (h : Together f g) (A : Op (ι × κ)) :
    coupled f g Aᴴ = (coupled f g A)ᴴ := by
  induction A using tensor_induction with
  | zero => rw [conjTranspose_zero,coupled_zero,conjTranspose_zero]
  | add X Y i j => rw [conjTranspose_add,coupled_add,coupled_add,i,j,conjTranspose_add]
  | tensor X Y =>
    rw [conjTranspose_kronecker,coupled_tensor,coupled_tensor,conjTranspose_mul,
      ← embed_star,← embed_star]
    exact (h _ _).eq

end Remote
end Gibbs
