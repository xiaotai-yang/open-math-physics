import Gibbs.Mask.Positive
import Gibbs.Locality.Supported

/-! # Locality through sums, real scalings and square roots -/
noncomputable section
open Finset Matrix Gibbs.Dilute NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs
variable {α : Type} [DecidableEq α] {Λ X Y S T : Finset α}
  {A B : Op (Bits Λ)} {p : ℝ}

lemma Supported.add (a : Supported X A) (b : Supported X B) : Supported X (A+B) :=
  fun x i => ⟨(a x i).1.add_left (b x i).1,(a x i).2.add_left (b x i).2⟩

lemma Supported.sum {ι : Type*} {I : Finset ι} {f : ι → Op (Bits Λ)}
    (h : ∀ i ∈ I, Supported X (f i)) : Supported X (∑ i ∈ I, f i) :=
  fun x i => ⟨Commute.sum_left _ _ _ (fun _ j => (h _ j x i).1),
    Commute.sum_left _ _ _ (fun _ j => (h _ j x i).2)⟩

lemma Supported.scale (a : Supported X A) (t : ℝ) : Supported X (t • A) :=
  fun x i => ⟨(a x i).1.smul_left _, (a x i).2.smul_left _⟩

lemma Supported.exp (a : Supported X A) : Supported X (NormedSpace.exp A) :=
  fun x i => ⟨(a x i).1.exp_left,(a x i).2.exp_left⟩

lemma Supported.adj (a : Supported X A) : Supported X Aᴴ := by
  intro x i
  have t (b : Axis) (h : Commute A (Gibbs.onsite Λ (x,b))) : Commute Aᴴ (Gibbs.onsite Λ (x,b)) := by
    have e := congrArg Matrix.conjTranspose h.eq
    rw [conjTranspose_mul,conjTranspose_mul,(onsite_hermitian _ _).eq] at e
    exact e.symm
  exact ⟨t _ (a x i).1,t _ (a x i).2⟩

lemma Supported.apart (a : Supported X A) (b : Supported Y B) (u : X ⊆ Λ) (v : Y ⊆ Λ)
    (d : Disjoint X Y) : Commute A B := by
  obtain ⟨P,rfl⟩ := Central.support a u
  obtain ⟨Q,rfl⟩ := Central.support b v
  exact localOp_disjoint _ _ d _ _

namespace Mask
local instance : CStarAlgebra (Op (Bits Λ)) where

def root (A : Op (Bits Λ)) := CFC.sqrt A

lemma root_local (a : Supported X A) : Supported X (root A) :=
  fun x i => ⟨(a x i).1.cfcₙ_nnreal NNReal.sqrt,(a x i).2.cfcₙ_nnreal NNReal.sqrt⟩

lemma root_one : root (1 : Op (Bits Λ)) = 1 := CFC.sqrt_one

lemma root_psd (A : Op (Bits Λ)) : 0 ≤ root A := CFC.sqrt_nonneg _

lemma root_herm (A : Op (Bits Λ)) : (root A).IsHermitian := (root_psd _).posSemidef.isHermitian

lemma root_mul (h : 0 ≤ A) : root A * root A = A := CFC.sqrt_mul_sqrt_self _ h

lemma root_prod (a : 0 ≤ A) (b : 0 ≤ B) (h : Commute A B) : root (A*B) = root A * root B := by
  have k : Commute (root B) (root A) := (h.cfcₙ_nnreal NNReal.sqrt).symm.cfcₙ_nnreal NNReal.sqrt
  apply (CFC.sqrt_eq_iff _ _ (h.mul_nonneg a b)
    (k.symm.mul_nonneg (root_psd _) (root_psd _))).mpr
  rw [k.mul_mul_mul_comm,root_mul a,root_mul b]

lemma root_norm (a : 0 ≤ A) : ‖root A‖^2 = ‖A‖ := by
  have k := Matrix.l2_opNorm_conjTranspose_mul_self (root A)
  rw [(root_herm A).eq,root_mul a] at k
  exact (pow_two _).trans k.symm

lemma corrected_local {F : Finset α → Op (Bits Λ)}
    (h : ∀ T ⊆ S, Supported T (F T)) (p : ℝ) : Supported S (corrected p F S) := by
  refine Supported.sum fun U i => ?_
  have u := mem_powerset.mp i
  apply Supported.scale
  refine Supported.sum fun T _ => ?_
  exact ((h _ (sdiff_subset.trans u)).weaken (sdiff_subset.trans u)).scale _


end Mask
end Gibbs
