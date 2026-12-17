import Magnets.Noise.Measurement

/-!
# A bound on the output fluctuations forces a bound on the signal at mixing
Separate two eigenstates of the evolved observable by a measurement of the
original observable. The maximizer and minimizer need not be product states.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Equilibrium Contraction
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b B : ℝ}

lemma chebyshev (D : Energy ι) (ρ : State ι) (m : avg ρ D.mat = a)
    (v : avg ρ (D.mat*D.mat) - a^2 ≤ B) (f : ι → ℝ)
    (q : ∀ i, (a-b)^2 * (1-f i) ≤ 8*(D.E i-a)^2) :
    (a-b)^2 * (1-avg ρ (diagTest D f)) ≤ 8*B := by
  have e := (variance_identity D ρ m).trans_le v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 8))
  rw [measured D ρ f (basis_test D f),← prob_total D ρ,← sum_sub_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have l := mul_le_mul_of_nonneg_left (q i) (prob_nn D ρ i)
  linarith

theorem distinguish (A : Op ι) (h : A.IsHermitian) (ρ σ : State ι)
    (m : avg ρ A = a) (n : avg σ A = b)
    (v : avg ρ (A*A) - a^2 ≤ B) (w : avg σ (A*A) - b^2 ≤ B)
    (p : ∀ X, ‖ρ.mean X-σ.mean X‖ ≤ ‖X‖) : (a-b)^2 ≤ 16*B := by
  let D := Energy.ofHermitian A h
  have r : D.mat = A := Energy.ofHermitian_mat _ _
  rw [← r] at m n v w
  let f := fun i => if (D.E i-a)^2 ≤ (D.E i-b)^2 then (1:ℝ) else -1
  have s (x : ℝ) : (a-b)^2 ≤ 2*((x-a)^2 + (x-b)^2) := by
    nlinarith only [sq_nonneg (2*x-a-b)]
  have i := chebyshev (b := b) D ρ m v f (by
    intro j
    dsimp [f]; split <;> nlinarith [s (D.E j)])
  have j := chebyshev (b := a) D σ n w (-f) (by
    intro j
    simp only [Pi.neg_apply,f]; split <;> nlinarith [s (D.E j)])
  rw [measured D σ _ (basis_test _ _),sub_sq_comm] at j
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib] at j
  rw [← measured D σ _ (basis_test D f)] at j
  have q := (Complex.re_le_norm _).trans ((p (diagTest D f)).trans
    (diag_bound D f (by intro j; unfold f; split <;> norm_num)))
  rw [Complex.sub_re] at q
  have z : avg ρ (diagTest D f) - avg σ (diagTest D f) ≤ 1 := q
  linarith only [i,j,mul_le_mul_of_nonneg_left z (sq_nonneg (a-b))]

end

lemma At.pair (h : At S t) {ρ σ ρ' σ' : State S.Space}
    (e : Evolves S.sampler t ρ ρ') (f : Evolves S.sampler t σ σ') (X : Op S.Space) :
    ‖ρ'.mean X - σ'.mean X‖ ≤ ‖X‖ := by
  rw [e,f]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (S.target.mean X) _).trans
  rw [norm_sub_rev (S.target.mean X)]
  linarith [h.2 ρ X,h.2 σ X]

lemma At.diameter (h : At S t) {X : Op S.Space} (p : X.IsHermitian)
    (e : S.target.mean X = 0) {B : ℝ}
    (b : ‖flow S.sampler t X * flow S.sampler t X - flow S.sampler t (X*X)‖ ≤ B) :
    ‖flow S.sampler t X‖^2 ≤ 16*B := by
  let D := Energy.ofHermitian _ (evolve_herm (S := S) p h.1)
  have r : D.mat = flow S.sampler t X := Energy.ofHermitian_mat _ _
  rw [← r] at b ⊢
  have m : avg S.target D.mat = 0 := by
    rw [avg,r,flow_stationary _ S.stationary,e,Complex.zero_re]
  apply diameter_bound D S.target m
  intro i j
  have a (l : S.Space) (ρ : State S.Space) (z : Evolves S.sampler t (D.eigenstate l) ρ) :
      avg ρ X = D.E l ∧ avg ρ (X*X) - (D.E l)^2 ≤ B := by
    constructor
    · rw [avg,z,← r]
      exact first_pure _ _
    · have y := (Complex.abs_re_le_norm _).trans (((D.eigenstate l).mean_bound _).trans b)
      rw [State.mean_diff,Complex.sub_re,← z] at y
      rw [← second_pure D l]
      unfold avg
      linarith only [(abs_le.mp y).1]
  obtain ⟨ρ,v⟩ := S.exists_output (D.eigenstate i) h.1
  obtain ⟨σ,w⟩ := S.exists_output (D.eigenstate j) h.1
  exact distinguish X p ρ σ (a _ _ v).1 (a _ _ w).1 (a _ _ v).2 (a _ _ w).2 (h.pair v w)

end Magnets
