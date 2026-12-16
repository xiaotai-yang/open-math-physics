import Gibbs.Marginals.Split

/-! # Mutual information as the cost of decorrelating a physical set -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Marginals
open Pieces Remote
variable {d : ℕ} {Λ I U V F X Y Z J R : Region d} {i : I ⊆ Λ} {u : U ⊆ Λ} {w : F ⊆ Λ}
  {ρ σ τ η : State (Bits Λ)} {ε δ c : ℝ}
def info (ρ : State (Bits Λ)) (I : Region d) :=
  H ρ I + H ρ (Λ \ I) - ρ.vonNeumann

lemma divergence (p : Push (clear ρ i) ρ σ) (a : ρ.Faithful) :
    ρ.entropy σ = info ρ I := by
  have v : (sub ρ i).Faithful := State.onAlgebra_faithful a _
  have g := (second ρ i).log_product v
  rw [split_test,map_one,mul_one,←sub_test,State.log_self] at g
  rw [←State.relabel_entropy ρ σ (split i).symm,←splitState,←splitState,
    State.entropy_congr rfl (independent p),State.entropy,State.mean_diff,Complex.sub_re,
    State.log_self,g,info,entropy ρ i,entropy ρ sdiff_subset]
  have h : (splitState ρ i).vonNeumann = ρ.vonNeumann := relabel _ _
  unfold State.vonNeumann at h ⊢
  linarith

lemma nonnegative (a : ρ.Faithful) (i : I ⊆ Λ) : 0 ≤ info ρ I := by
  obtain ⟨σ,g⟩ := (clear_ucp ρ i).process.output ρ
  have b := keeps_positive a (State.onAlgebra_faithful a _) g
  rw [←divergence g a]
  exact State.covered_nonneg _ _ (State.covered_of_faithful _ _ b)

lemma factor_reset {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {τ ν : State α} (e : Op α →⋆ₐ[ℂ] Op β) (h : τ.mat = ν.mat) (A : Op β) :
    reset e τ A = reset e ν A := by
  simp only [reset,element,State.eval_congr _ _ h]

lemma joined (a : I ⊆ F) (w : F ⊆ Λ) :
    (localOp w).comp (localOp a) = localOp (a.trans w) := by
  exact DFunLike.ext _ _ fun X => localOp_trans a w X

lemma smaller (p : Push (clear ρ i) ρ σ) (a : I ⊆ F) (w : F ⊆ Λ) :
    Push (clear (sub ρ w) a) (sub ρ w) (sub σ w) := by
  intro A
  rw [sub_test,p,sub_test,clear,clear,replace_apply,replace_apply]
  change ρ.mean (reset (localOp (a.trans w)) (sub ρ (a.trans w)) (localOp w A)) =
    ρ.mean (localOp w (reset (localOp a) (sub (sub ρ w) a) A))
  rw [factor_reset _ (nested ρ a w) A,←reset_embed,joined]

end Gibbs.Marginals
