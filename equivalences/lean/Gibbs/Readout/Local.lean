import Gibbs.Readout.Ball
import Gibbs.Readout.Moment

/-! # An observable on one open ball reads the changed expectation -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

open Detector

lemma Uniform.test (u : Uniform F n r ε) (m : H ∈ F)
    (i : I ⊆ H.sites) (o : I.Nonempty) (b : I.card ≤ n)
    (X : Op (Bits I)) (k : ‖X‖ ≤ 10) :
    ∃ A : Op (Bits (hood H.sites I r)), ‖A‖ ≤ 10 ∧
      ‖localOp hood_sub A - smooth H.energy (localOp i X)‖ ≤ ε ∧
      ∀ E : Exterior H.sites (hood H.sites I r),
        ‖E.value H.energy (localOp hood_sub A) - E.value H.energy (localOp i X)‖ ≤ ε := by
  have j : hood H.sites I r ⊆ H.sites := hood_sub
  refine ⟨smooth (H.piece j) (localOp (sub_hood i) X),
    (bound _ _).trans ((localOp_norm _ _).trans k),?_,?_⟩
  · exact u H m I i o b X k (StarAlgHom.id ℂ (Op H.Space)) H.energy (by rw [H.energy_mat];exact Agrees.refl _ _)
  intro E
  let f := leftOp H.Space (Bath E.m)
  let K := E.energy H.energy
  have l := u H m I i o b X k f K (E.agrees j)
  change ‖K.gibbs.mean _ - K.gibbs.mean (f (localOp i X))‖ ≤ ε
  rw [←preserved K (f _),←State.mean_diff]
  exact (K.gibbs.mean_bound _).trans l

lemma variance (g : GapAt H.sampler H.target γ)
    (ht : 0 ≤ t) (u : exp (-γ*t) ≤ ε) (a : ε ≤ 1) {X P B : Op H.Space}
    (k : ‖X‖ ≤ 1) (b : ‖P - flow H.sampler t (H.energy.center X)‖ ≤ ε) (m : ‖P‖ ≤ 10)
    (q : ‖B - smooth H.energy P‖ ≤ ε) :
    amp H.target B ^ 2 ≤ 202*ε := by
  have f := kms g ht u k b m
  have c := (triangle H.target B (smooth H.energy P)).trans (add_le_add le_rfl q)
  have v := nn H.target B
  have l := (exp_pos _).le.trans u
  have p := pow_le_pow_left₀ v c 2
  nlinarith only [p, f, sq_nonneg (amp H.target (smooth H.energy P) - ε),
    mul_le_mul_of_nonneg_left a l]

end Gibbs.Readout
