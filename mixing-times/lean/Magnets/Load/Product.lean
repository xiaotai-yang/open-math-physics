import Magnets.Device.Ground

/-! # A product of two physical signals can be read port by port

The larger projection T is allowed to include all other penalty terms
in the patch. We only need that its range is in both ground spaces.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}

omit [DecidableEq μ] in
lemma separate_product (h : Commute P X) (e : Commute P B) (f : Commute X A) :
    P*X*(A*B)*(P*X) = (P*A*P)*(X*B*X) := by
  have v := h.symm.mul_left e.symm
  calc
    _ = P*A*(X*B*P)*X := by
      rw [Matrix.mul_assoc P X,←Matrix.mul_assoc X A,f.eq]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [v.eq];simp only [Matrix.mul_assoc]

omit [DecidableEq μ] in
lemma read_product (p : Projection P) (q : Projection X) (u : Commute P X)
    (g : P*T=T) (i : X*T=T) (t : T.IsHermitian)
    (h : Commute P B) (k : Commute P V) (l : Commute X A) (m : Commute X W)
    (s : P*A*P=P*W*P) (r : X*B*X=X*V*X) :
    T*(A*B)*T = T*(W*V)*T := by
  refine under_eq (P:=P*X) (by rw [Matrix.mul_assoc,i,g]) t (proj_product p q u).herm ?_
  rw [separate_product u h l,separate_product u k m,s,r]

end Chiral
end Magnets
