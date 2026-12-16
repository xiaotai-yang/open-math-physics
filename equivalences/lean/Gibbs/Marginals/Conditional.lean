import Gibbs.Marginals.Information

/-! # Conditional mutual information from one use of data processing -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Marginals
open Pieces Remote
variable {d : ℕ} {Λ I U V F X Y Z J R : Region d} {i : I ⊆ Λ} {u : U ⊆ Λ} {w : F ⊆ Λ}
  {ρ σ τ η : State (Bits Λ)} {ε δ c : ℝ}
def missed (ρ : State (Bits Λ)) (I F V : Region d) :=
  H ρ F - H ρ (F \ I) - (H ρ V - H ρ (V \ I))

lemma decreasing (v : ρ.Faithful) (a : I ⊆ F) (w : F ⊆ Λ) :
    info (sub ρ w) I ≤ info ρ I := by
  obtain ⟨σ,p⟩ := (clear_ucp ρ (a.trans w)).process.output ρ
  have b := keeps_positive v (State.onAlgebra_faithful v _) p
  rw [←divergence p v,←divergence (smaller p a w) (State.onAlgebra_faithful v _)]
  exact (restrict_entropy (localOp w) (State.covered_of_faithful ρ σ b)
    (sub_test ρ w) (sub_test σ w)).2

lemma difference (ρ : State (Bits Λ)) (a : I ⊆ F) (w : F ⊆ Λ) :
    missed ρ I F Λ = info ρ I - info (sub ρ w) I := by
  rw [missed,info,info,full,restrict ρ w a,restrict ρ w sdiff_subset,entropy ρ w]
  ring

lemma zero_le (v : ρ.Faithful) (a : I ⊆ F) (w : F ⊆ Λ) : 0 ≤ missed ρ I F Λ := by
  rw [difference ρ a w]
  exact sub_nonneg.mpr (decreasing v a w)

theorem chain (v : ρ.Faithful) (a : I ⊆ F) (b : F ⊆ V) (g : V ⊆ Λ) :
    0 ≤ missed ρ I F V := by
  have h := zero_le (ρ := sub ρ g) (State.onAlgebra_faithful v _) a b
  rw [missed,restrict ρ g b,restrict ρ g (sdiff_subset.trans b),restrict ρ g (Subset.refl V),
    restrict ρ g sdiff_subset] at h
  exact h

theorem shrink (v : ρ.Faithful) (a : I ⊆ F) (b : F ⊆ U) (g : V ⊆ Λ) (h : U ⊆ V) :
    missed ρ I U V ≤ missed ρ I F V := by
  have k := chain v a b (h.trans g)
  unfold missed at k ⊢
  linarith

lemma total (ρ : State (Bits Λ)) (I F : Region d) :
    missed ρ I F Λ = H ρ F - H ρ (F \ I) - (ρ.vonNeumann - H ρ (Λ \ I)) := by
  rw [missed,full]

end Gibbs.Marginals
