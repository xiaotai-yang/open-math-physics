import Gibbs.Transport.Product

/-! # A mutual information bound measured using only the original crossing terms -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
lemma Ensemble.information (p : Ensemble H j ρ) (a : ρ.Faithful) :
    Marginals.info ρ I ≤ 2 * cutMass H.sites I H.D := by
  obtain ⟨σ,g,h⟩ := p.decorrelate a
  have o : σ.mean (H.sever j).mat = ρ.mean (H.sever j).mat := by
    rw [Sample.sever_mat,State.mean_add,State.mean_add,
      clear_agree g (Supported.of_local j _),g,clear_fixed ρ j
        sdiff_disjoint.symm (Supported.of_local sdiff_subset _)]
  have b (τ : State H.Space) :
      |(τ.mean (H.sever j).mat).re - (τ.mean H.energy.mat).re| ≤
        cutMass H.sites I H.D := by
    rw [←Complex.sub_re,←State.mean_diff]
    exact (Complex.abs_re_le_norm _).trans ((τ.mean_bound _).trans (Crossing.sever_norm H j))
  have m := (abs_le.mp (b σ)).1
  rw [o] at m
  linarith only [m,(abs_le.mp (b ρ)).2,h]

lemma disturbed_info (H : Sample d) (w : I ⊆ U) (u : U ⊆ H.sites)
    (E : Exterior H.sites U) :
    Marginals.info (changed H E) I ≤ 2 * cutMass H.sites I H.D :=
  (disturbed H w u E).information (State.onAlgebra_faithful (E.energy H.energy).faithful _)

lemma original_info (H : Sample d) (j : I ⊆ H.sites) :
    Marginals.info H.target I ≤ 2 * cutMass H.sites I H.D :=
  (original H j).information H.faithful

end Gibbs.Transport
