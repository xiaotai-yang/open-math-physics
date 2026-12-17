import Magnets.Ward.Pieces
import Magnets.Ward.Shift

/-!
# A finite expansion by local vector currents

A single edge may occur many times, with increasing supports and decreasing
norms. The eighth power absorbs the sites lost in commutator estimates.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}


structure Term (Λ : Region 2) where
  sites : Region 2
  left : Site 2
  right : Site 2
  val : Axis → Op (Bits Λ)
  size : ℝ
  fits : left ∈ sites ∧ right ∈ sites
  near : Small sites sites.card
  support : ∀ a, Supported sites (val a)
  vector : Polar val
  real : ∀ a, (val a)ᴴ = val a
  norm : ∀ a, ‖val a‖ ≤ size

def Term.df (e : Term Λ) (f : Profile) := f e.right - f e.left
def Term.fee (e : Term Λ) := cost e.sites ^ 8 * e.size
def Term.part (e : Term Λ) (a : Axis) (f : Profile) := e.df f • e.val a

lemma Term.nonneg (e : Term Λ) : 0 ≤ e.size := (norm_nonneg _).trans (e.norm 0)
lemma Term.fee_nonneg (e : Term Λ) : 0 ≤ e.fee :=
  mul_nonneg (pow_nonneg (cost_nonneg _) _) e.nonneg

def Lipschitz (u : ℝ) (f : Profile) :=
  ∀ (x y : Site 2) (r : ℕ), Near r x y → ‖f y - f x‖ ≤ u*r

def Within (S : Region 2) (f : Profile) := ∀ x ∉ S, f x = 0

lemma Lipschitz.starred (p : Lipschitz u f) : Lipschitz u (star f) := by
  intro x y r h
  rw [Pi.star_apply,Pi.star_apply,← star_sub,norm_star]
  exact p _ _ r h

lemma Lipschitz.shift (p : Lipschitz u f) (z : Site 2) : Lipschitz u (offset f z) := by
  intro x y r h
  rw [offset_eval,offset_eval,sub_sub_sub_cancel_right]
  exact p _ _ r h

lemma Within.starred (p : Within S f) : Within S (star f) :=
  fun x k => by rw [Pi.star_apply,p x k,star_zero]

lemma Term.slope (p : Lipschitz u f) (i : 0 ≤ u) (e : Term Λ) :
    ‖e.df f‖ ≤ u * cost e.sites :=
  (p _ _ _ (e.near _ e.fits.1 _ e.fits.2)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) i)

lemma Term.part_bound (e : Term Λ) (a : Axis) (p : Lipschitz u f) (i : 0 ≤ u) (k : n ≤ 7) :
    cost e.sites ^ n * ‖e.part a f‖ ≤ e.fee * u := by
  have v := cost_nonneg e.sites
  have w := e.nonneg
  rw [part,norm_smul]
  calc
    _ ≤ cost e.sites ^ n * (u * cost e.sites * e.size) := by
      gcongr
      · exact e.slope p i
      · exact e.norm _
    _ = cost e.sites ^ (n+1) * e.size * u := by ring
    _ ≤ _ := by
      unfold fee
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (cost_one _) (by omega)) w) i

lemma Term.silent (e : Term Λ) (a : Axis) (p : Within S f) (q : Disjoint e.sites S) :
    e.part a f = 0 := by
  rw [part,df,p _ (disjoint_left.mp q e.fits.2),p _ (disjoint_left.mp q e.fits.1),
    sub_self,zero_smul]

structure Expansion (X : Stream Λ) (r : ℕ) (K : ℝ) where
  index : Type
  all : Finset index
  term : index → Term Λ
  small : ∀ i ∈ all, Small (term i).sites r
  budget : ∀ S : Region 2,
    ∑ i ∈ all, (if Disjoint (term i).sites S then 0 else (term i).fee) ≤ K*S.card
  formula : ∀ a f, X a f = ∑ i ∈ all, (term i).part a f

lemma Expansion.current (E : Expansion X r K) : IsCurrent X := by
  refine ⟨?_,?_,?_⟩
  · intro a
    simp [E.formula,Term.part,Term.df]
  · intro a f
    simp only [E.formula,Term.part,Term.df,conjTranspose_sum,conjTranspose_smul,
      Term.real,Pi.star_apply,star_sub]
  · intro f
    constructor
    · intro a
      rw [E.formula,turn_sumR]
      exact sum_eq_zero fun i _ => by
        rw [Term.part,turn_smulR,(E.term i).vector.same,smul_zero]
    · intro a b c z y
      simp only [E.formula,turn_sumR,Finset.smul_sum]
      exact sum_congr rfl fun i _ => by
        rw [Term.part,Term.part,turn_smulR,(E.term i).vector.other y,smul_comm]

end Magnets.Ward
