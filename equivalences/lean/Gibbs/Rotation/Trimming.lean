import Gibbs.Rotation.Signal

/-! # Discard an exterior block at the cost of its failure probability -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

lemma trim_error {μ : Type} [Fintype μ] [DecidableEq μ] (ρ : State μ)
    {P X : Op μ} (p : Projection P) (k : Commute P X) :
    ‖ρ.mean X - ρ.mean (P*X*P)‖ ≤ wt ρ (1-P) * ‖X‖ := by
  have a := cut ρ p.other X
  have b : (1-P)*X*(1-P) = X-P*X*P := by
    rw [Matrix.mul_sub,mul_one,Matrix.sub_mul,one_mul,Matrix.sub_mul,← k.eq,Matrix.mul_assoc P X P,← k.eq,← Matrix.mul_assoc,p.sq]
    abel
  rwa [b,State.mean_diff] at a

lemma trim_local (v : Vacuum D) (ρ : State (D.V Λ)) (j : Local D i A)
    (w : W ⊆ Λ) (t : Disjoint W I) :
    ‖ρ.mean A - ρ.mean (pass v Λ W * A * pass v Λ W)‖ ≤
      wt ρ (miss v Λ W) * ‖A‖ :=
  trim_error ρ (pass_proj v Λ W) ((pass_local v w).commutes j t)

lemma outside_pass (v : Vacuum D) (Λ I W : Region d) :
    pass v Λ (I \ W) * pass v Λ W = pass v Λ (W \ I) * pass v Λ I := by
  rw [pass_mul,pass_mul,sdiff_union_self_eq_union,sdiff_union_self_eq_union,union_comm]

lemma union_left (I W : Region d) :
    (I ∪ W) \ I = W \ I := by
  ext
  simp
  tauto

lemma union_right (I W : Region d) : (I ∪ W) \ W = I \ W := by
  ext
  simp
  tauto

end Rotation
end Gibbs
