import ThermalSeparability.Hot.Exponential
import JointAreaLaws.Algebra

/-! Growth of a supported operator under one deletion generator.
The incident norm assumption is charged only at sites already in the support. -/
noncomputable section
namespace ThermalSeparability.Hot
open Matrix Finset Gibbs JointAreaLaws
open scoped Matrix.Norms.L2Operator

variable {D d r k : ℕ} {Λ : Box D d} {b : ℝ} (H : Λ.Local r b)

def K (S : Λ.Region) := -(∑ Z : Λ.Region with Z ⊆ S, H.term Z)

def E (S : Λ.Region) := NormedSpace.exp (K H S)

def step (S : Λ.Region) (x : Λ.Point) :=
  insertGen (K H S) (K H (S.erase x))

theorem K_hermitian (S : Λ.Region) : (K H S).IsHermitian := by
  unfold K
  apply IsHermitian.neg
  unfold IsHermitian
  rw [conjTranspose_sum]
  exact sum_congr rfl fun Z _ => (H.hermitian Z).eq

theorem E_hermitian (S : Λ.Region) : (E H S).IsHermitian := (K_hermitian H S).exp

theorem E_local (S : Λ.Region) : Λ.Supported S (E H S) := by
  apply Box.Supported.exp
  unfold K
  rw [← zero_sub]
  exact (Box.Supported.zero S).sub (Box.Supported.sum _ _ fun Z hz =>
    (H.support Z).mono (mem_filter.mp hz).2)

theorem E_top : E H univ = (H.E.Z : ℂ) • H.σ.mat := by
  unfold E K
  rw [H.E.boltzmann,H.total]
  simp

def action (x : Λ.Point) (X : Op Λ.Config) (Z : Λ.Region) :=
  (if x ∈ Z then 0 else X * H.term Z) - H.term Z * X

theorem step_eq (S : Λ.Region) (x : Λ.Point) (X : Op Λ.Config) :
    step H S x X = ∑ Z : Λ.Region with Z ⊆ S, action H x X Z := by
  have f : (univ.filter fun Z : Λ.Region => Z ⊆ S.erase x) =
      ((univ.filter fun Z : Λ.Region => Z ⊆ S).filter fun Z => x ∉ Z) := by
    ext Z
    simp only [mem_filter, mem_univ, true_and, subset_iff]
    simp only [mem_erase]
    grind
  rw [step, insert_apply, K, K, f, Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg,
    Finset.mul_sum, Finset.sum_mul, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro Z _
  simp [action,ite_not]

theorem step_one (S : Λ.Region) (x : Λ.Point) :
    step H S x 1 = ∑ Z ∈ (univ.filter fun Z : Λ.Region => Z ⊆ S ∧ x ∈ Z), -H.term Z := by
  rw [step_eq]
  conv_rhs => rw [← filter_filter, sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  by_cases h : x ∈ Z <;> simp [action,h]

theorem action_support {x : Λ.Point} {U : Λ.Region} {X : Op Λ.Config} (hX : Λ.Supported U X)
    (Z : Λ.Region) : Λ.Supported (U ∪ Z) (action H x X Z) := by
  have a := hX.mono (subset_union_left (s₂ := Z))
  have c := (H.support Z).mono (subset_union_right (s₁ := U))
  unfold action
  split
  · exact (Box.Supported.zero _).sub (c.mul a)
  · exact (a.mul c).sub (c.mul a)

theorem action_disjoint {x : Λ.Point} {U Z : Λ.Region} {X : Op Λ.Config}
    (hx : x ∈ U) (hX : Λ.Supported U X) (hd : Disjoint U Z) :
    action H x X Z = 0 := by
  rw [action,if_neg (disjoint_left.mp hd hx), hX.comm (H.support Z) hd,sub_self]

theorem action_norm (x : Λ.Point) (X : Op Λ.Config) (Z : Λ.Region) :
    ‖action H x X Z‖ ≤ 2 * ‖X‖ * ‖H.term Z‖ := by
  apply (norm_sub_le _ _).trans
  have h := norm_mul_le (H.term Z) X
  have g := norm_mul_le X (H.term Z)
  split
  · rw [norm_zero]
    nlinarith [norm_nonneg (X * H.term Z)]
  · nlinarith

/-- A bound on all tests of support size at most n which can arise
after inserting interactions touching x. -/
def Bound (S : Λ.Region) (x : Λ.Point) (w M : ℝ) (n : ℕ) (G : Op Λ.Config →ₗ[ℝ] ℝ) :=
  ∀ U : Λ.Region, U ⊆ S → x ∈ U → U.card ≤ n →
    ∀ X : Op Λ.Config, Λ.Supported U X → |G X| ≤ M * w ^ U.card * ‖X‖

end ThermalSeparability.Hot
