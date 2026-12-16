import Gibbs.Transport.Charge

/-! # Summing the costs of crossing terms -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
def price (d R : ℕ) (J δ : ℝ) (V Z : Region d) :=
  piecesPerTerm d R * δ * (J*V.card) + 2 * (J*Z.card)

lemma Moves.crossing_cost (p : Moves (H := H) j T ρ σ) (a : ρ.Faithful) (z : 0 ≤ δ)
    (q : Safe (H := H) j ρ T R Z δ) (r : RangeOn H.sites H.D R)
    (s : Incident H.sites H.D b) (e : Edge H.sites I R V)
    (v : V ⊆ H.sites) (m : Z ⊆ H.sites) :
    change ρ σ (∑ X ∈ crossing H.sites I, Gibbs.term H.sites H.D X) ≤ price d R b δ V Z := by
  rw [change,sum_mean,sum_mean,Complex.re_sum,Complex.re_sum,←sum_sub_distrib]
  apply (sum_le_sum fun X h => p.charge a z q r h).trans
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←sum_filter]
  exact add_le_add (mul_le_mul_of_nonneg_left (e.budget v r s)
    (mul_nonneg (pieces_pos d R).le z)) (mul_le_mul_of_nonneg_left
      (s.budget m _ ((filter_subset _ _).trans sdiff_subset)
        (fun _ h => (mem_filter.mp h).2)) zero_le_two)

lemma Moves.energy (p : Moves (H := H) j T ρ σ) (a : ρ.Faithful) (z : 0 ≤ δ)
    (q : Safe (H := H) j ρ T R Z δ) (r : RangeOn H.sites H.D R)
    (s : Incident H.sites H.D b) (e : Edge H.sites I R V)
    (v : V ⊆ H.sites) (m : Z ⊆ H.sites)
    (k : Push T (Marginals.sub ρ j) (Marginals.sub ν j)) :
    change ρ σ H.energy.mat ≤ price d R b δ V Z +
      change ρ ν (localOp j (total I H.D)) := by
  have h := p.crossing_cost a z q r s e v m
  rw [Sample.energy_mat,crossing_decomp j]
  unfold change at h ⊢
  simp only [State.mean_add,Complex.add_re,p.inside k,
    p.outside _ (localOp_disjoint _ j sdiff_disjoint _)]
  linarith only [h]

end Gibbs.Transport
