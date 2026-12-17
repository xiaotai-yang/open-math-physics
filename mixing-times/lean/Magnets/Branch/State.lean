import Magnets.Branch.Axes

/-! # Real pure Lee–Yang states and the signed transverse correlation -/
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

structure Branch (s : ι → ℝ) (ρ : State (Bits Λ)) : Prop extends Network s ρ.mat where
  pure : ∀ A, ρ.mat*A*ρ.mat = ρ.mean A • ρ.mat

def bond (s : ι → ℝ) (ρ : State (Bits Λ)) (i j : Λ) :=
  -(s i.val*s j.val) * (ρ.mean (J i * J j)).re

omit [DecidableEq ι] in
lemma off {i j : Λ} (h : i ≠ j) : i.val ∉ ({j.val}:Finset ι) :=
  fun e => h (Subtype.ext (mem_singleton.mp e))
omit [DecidableEq ι] in
lemma at_self (i : Λ) : i.val ∈ ({i.val}:Finset ι) := mem_singleton_self _

lemma bond_symm (s : ι → ℝ) (ρ : State (Bits Λ)) (i j : Λ) :
    bond s ρ i j = bond s ρ j i := by
  by_cases h : i = j
  · rw [h]
  rw [bond,bond,mul_comm (s i.val),(center_j (supp_j (at_self i)) (off (Ne.symm h))).eq]

lemma cov_comm (ρ : State (Bits Λ)) (h : Commute A B) :
    covariance ρ A B = covariance ρ B A := by
  rw [covariance,covariance,h.eq,mul_comm]

omit [DecidableEq ι] in
lemma sign_abs (s : ι → ℝ) (g : Signs s) (x : ι) : |s x| = 1 := by
  rcases (g x).cases with h|h <;> simp [h]

lemma Branch.mean_plain (p : Branch s ρ) (h : Plain A) : conj (ρ.mean A) = ρ.mean A :=
  (p.real.mul h).tr

lemma Branch.mean_skew (p : Branch s ρ) (h : Plain A) (k : Aᴴ = -A) : ρ.mean A = 0 := by
  have e := ρ.mean_star A
  rw [k,State.mean_neg,Complex.star_def,p.mean_plain h] at e
  linear_combination -e/2

lemma Branch.mean_j (p : Branch s ρ) (i : Λ) : ρ.mean (J i) = 0 :=
  p.mean_skew (plain_j _) (skew_j _)

lemma Branch.mixed (p : Branch s ρ) (h : Plain A) (u : Aᴴ = A) (c : Commute (J i) A) :
    ρ.mean (J i*A) = 0 := p.mean_skew ((plain_j i).mul h)
  (by rw [conjTranspose_mul,u,skew_j,Matrix.mul_neg,c.eq])

lemma Branch.cov_norm (p : Branch s ρ) (h : Plain A) (k : Plain B) :
    ‖covariance ρ A B‖ = |(covariance ρ A B).re| := by
  have a : conj (covariance ρ A B) = covariance ρ A B := by
    rw [covariance,map_sub,map_mul,p.mean_plain h,p.mean_plain k,p.mean_plain (h.mul k)]
  calc
    _ = ‖((covariance ρ A B).re:ℂ)‖ := by rw [Complex.conj_eq_iff_re.mp a]
    _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs]

lemma Branch.negative (p : Branch s ρ) (i j : Λ) (u v : Direction) :
    (covariance ρ (insert s i u) (insert s j v)).re ≤ 0 := by
  have e := rayleigh p.toNetwork (Network.one p.signs) i j u v
  simp only [value,mul_one,State.trace_mat,Complex.one_re,one_mul] at e
  rw [covariance,Complex.sub_re,Complex.mul_re,show (ρ.mean (insert s i u)).im = 0 from
    Complex.conj_eq_iff_im.mp (p.mean_plain (plain_insert _ _ _)),zero_mul,sub_zero]
  rw [Matrix.mul_assoc] at e
  exact sub_nonpos.mpr e

end Magnets.Lee
