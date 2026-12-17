import Magnets.Release.Parts

/-!
# Two-site control implies arbitrary-region clustering in a pure branch

Only the pair bound on S × T enters. There is no tensor-product or
diagonality assumption on the observables on the two regions.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}
variable {p q : Compass}

lemma contractive (b : Branch s ρ) (q : Disjoint S T) (l : S ⊆ Λ) (m : T ⊆ Λ)
    (i : S.Nonempty) (j : T.Nonempty) (a : Supported S A) (g : Supported T G)
    (h : ‖A‖ ≤ 1) (k : ‖G‖ ≤ 1) (w : 0 < t)
    (v : ∀ x y : Λ, x.val ∈ S → y.val ∈ T → bond s ρ x y ≤ 4*t^4) :
    ‖covariance ρ A G‖ ≤ 296*S.card*T.card*t := by
  obtain ⟨R,Q,f,r,u,z,o,p,e⟩ := split_complex g m k
  have n := pair_limit b q l m i j a f u h o w v
  have y := pair_limit b q l m i j a r z h p w v
  have x : covariance ρ A G = covariance ρ A R + Complex.I*covariance ρ A Q := by
    rw [e]
    simp only [covariance,Matrix.mul_add,Matrix.mul_smul,State.mean_add,State.mean_smul]
    ring
  rw [x]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  linarith only [n,y]

theorem regions (b : Branch s ρ) (q : Disjoint S T) (l : S ⊆ Λ) (m : T ⊆ Λ)
    (i : S.Nonempty) (j : T.Nonempty) (a : Supported S A) (g : Supported T G) (w : 0 < t)
    (v : ∀ x y : Λ, x.val ∈ S → y.val ∈ T → bond s ρ x y ≤ 4*t^4) :
    ‖covariance ρ A G‖ ≤ 296*S.card*T.card*t*‖A‖*‖G‖ := by
  rcases (norm_nonneg A).eq_or_lt with e|e
  · simp [norm_eq_zero.mp e.symm,covariance,State.mean]
  rcases (norm_nonneg G).eq_or_lt with f|f
  · simp [norm_eq_zero.mp f.symm,covariance,State.mean]
  obtain ⟨X,r,p,z⟩ := normalized a e
  obtain ⟨Y,o,h,u⟩ := normalized g f
  calc
    _ = ‖(‖A‖:ℂ)*(‖G‖:ℂ)*covariance ρ X Y‖ := by
      rw [← cov_smul,← z,← u]
    _ ≤ _ := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_pos e,abs_of_pos f]
      exact (mul_le_mul_of_nonneg_left (contractive b q l m i j r o p h w v)
        (mul_pos e f).le).trans_eq (by ring)

end Magnets.Lee
