import Magnets.Release.Bound

/-!
# From qubit pairs to one side, then to both sides

Both applications of the adaptive bound are independent of Hilbert
space dimension. The only size factors are sums over sites.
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

theorem single_test (s : ι → ℝ) (i : Λ) (e : i.val ∉ S) : Tests s Λ S {i.val} 0 2 := by
  intro j h ρ b A m v
  have n : i ≠ j := by rintro rfl;contradiction
  have u := center m (off n.symm)
  rw [fee,indices_one,sum_singleton,zero_add,cov_comm _ u.2.symm,bond_symm]
  exact b.one n m v

lemma cost_single (s : ι → ℝ) (ρ : State (Bits Λ)) (S : Finset ι) (i : Λ) :
    cost s ρ S {i.val} 0 2 = 2*∑ j ∈ indices Λ S, bond s ρ i j := by
  rw [cost,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [fee,indices_one,sum_singleton,zero_add,bond_symm]

theorem general_test (s : ι → ℝ) (q : Disjoint S T) (l : T ⊆ Λ) (p : 0 < u) :
    Tests s Λ S T (4*u) (8/u) := by
  intro i m ρ b G g v
  have h : i.val ∉ T := disjoint_left.mp q m
  have k := (single_test s i h).cov le_rfl (by norm_num) l
    (disjoint_singleton_right.mpr h) g (supp_z (at_self i)) (herm_z i) v (norm_z i).le p b
  rw [cost_single] at k
  rw [cov_comm _ (center g h).2.symm,fee]
  exact k.trans_eq (by ring)

theorem both_sides (b : Branch s ρ) (q : Disjoint S T) (l : S ⊆ Λ) (m : T ⊆ Λ)
    (a : Supported S A) (g : Supported T G) (e : G.IsHermitian)
    (h : ‖A‖ ≤ 1) (k : ‖G‖ ≤ 1) (p : 0 < u) (w : 0 < v) :
    ‖covariance ρ A G‖ ≤ 4*(v+cost s ρ S T (4*u) (8/u)/v) :=
  (general_test s q m p).cov (by positivity) (by positivity) l q a g e h k w b

end Magnets.Lee
