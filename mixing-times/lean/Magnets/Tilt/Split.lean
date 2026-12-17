import Gibbs.Marginals.Information

/-! # Two comparison states for a cut -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

open Marginals

def Joined (I : Region d) (ρ ω σ : State (Bits Λ)) :=
  ∀ ⦃A B⦄, Supported I A → Supported (Λ \ I) B →
    σ.mean (A*B) = ρ.mean A * ω.mean B

lemma Joined.inside (j : Joined I ρ ω σ) (h : Supported I A) :
    σ.mean A = ρ.mean A := by simpa using j h (Supported.one _)

lemma Joined.outside (j : Joined I ρ ω σ) (h : Supported (Λ \ I) A) :
    σ.mean A = ω.mean A := by simpa using j (Supported.one _) h

theorem join_exists (ρ ω : State (Bits Λ)) (i : I ⊆ Λ) :
    ∃ σ, Joined I ρ ω σ ∧ σ.vonNeumann = Marginals.H ρ I + Marginals.H ω (Λ \ I) := by
  let τ := (Marginals.sub ρ i).prod (Marginals.sub ω (sdiff_subset : Λ \ I ⊆ Λ))
  refine ⟨τ.relabel (Gibbs.split i),?_,?_⟩
  · intro A B a b
    obtain ⟨A,rfl⟩ := Central.support a i
    obtain ⟨B,rfl⟩ := Central.support b sdiff_subset
    rw [←split_test,splitState,State.relabel_cancel]
    exact (State.prod_mean _ _ _ _).trans (by rw [sub_test,sub_test])
  rw [relabel,entropy _ i,entropy _ sdiff_subset]
  unfold τ State.vonNeumann
  rw [State.negEntropy_prod,neg_add]

theorem decorrelate (g : ω.Faithful) (i : I ⊆ Λ) :
    ∃ σ, Joined I ω ω σ ∧ σ.negEntropy ≤ ω.negEntropy := by
  obtain ⟨σ,j,h⟩ := join_exists ω ω i
  refine ⟨σ,j,?_⟩
  have b := nonnegative g i
  rw [info,←h,State.vonNeumann,State.vonNeumann] at b
  linarith

lemma von_nn {μ : Type} [Fintype μ] [DecidableEq μ] (η : State μ) :
    0 ≤ η.vonNeumann := by
  rw [State.vonNeumann]
  exact neg_nonneg.mpr (sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (η.pos i)
    (log_nonpos (η.pos i) (η.prob_le_one i))))

theorem change_region (ρ ω : State (Bits Λ)) (i : I ⊆ Λ) :
    ∃ σ, Joined I ρ ω σ ∧ σ.negEntropy-ω.negEntropy ≤ (I.card:ℝ) := by
  obtain ⟨σ,j,h⟩ := join_exists ρ ω i
  refine ⟨σ,j,?_⟩
  have m := (le_abs_self _).trans (splitState ω i).conditional_bound
  rw [State.conditional,State.vonNeumann_congr (second ω i).unique,←entropy,
    splitState,relabel,card_bits,Nat.cast_pow,log_pow] at m
  have g : (I.card:ℝ)*log (↑(2:ℕ):ℝ) ≤ I.card := by
    apply mul_le_of_le_one_right (by positivity)
    simpa [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(↑(2:ℕ):ℝ))
  rw [entropy ρ i] at h
  have n := von_nn (Marginals.sub ρ i)
  unfold State.vonNeumann at m h n
  linarith

end Chiral
end Magnets
