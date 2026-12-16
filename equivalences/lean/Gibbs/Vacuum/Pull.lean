import Gibbs.Vacuum.Back
import Gibbs.Vacuum.Union
import Gibbs.Register.Propagation

/-! # Transfer the union bound through a circuit -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
namespace Vacuum
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}
variable {D : Layout d} {v : Vacuum D} {i : I ⊆ Λ} {t : T ⊆ Λ} {ω : State (D.V Λ)} {δ ε : ℝ}

variable {U : Op (D.V Λ)} {z M : ℕ}

def reverseState (u : Range D U r) (ρ : State (D.V Λ)) :=
  ρ.conjBy (show Uᴴ ∈ unitary _ from Unitary.star_mem u.unit)

def post (v : Vacuum D) (u : Range D U r) := (v.state Λ).conjBy u.unit

lemma compare (u : Range D U r) (i : I ⊆ Λ)
    (h : v.loss (reverseState u ω) (hood_sub : hood Λ I r ⊆ Λ) ≤ δ) :
    Within (ω.onAlgebra (D.incl i)) ((post v u).onAlgebra (D.incl i)) (4*sqrt δ) := by
  have a := distance h
  apply distance_tests
  intro X e n
  obtain ⟨B,w⟩ := u.pull i (Local.at D i X)
  have y : (D.incl (hood_sub : hood Λ I r ⊆ Λ) B).IsHermitian := by
    rw [w]
    exact back_herm _ (embed_hermitian _ e)
  have g : ‖B‖ ≤ 1 := (norm_of _ y).trans (by
    rw [w]
    exact (back_bound u.unit _ _).trans n)
  have m := (a.tests B).trans (mul_le_of_le_one_right a.nonneg g)
  rw [← same_tests (v.read (hood_sub : hood Λ I r ⊆ Λ)) B,
    State.onAlgebra_mean,State.onAlgebra_mean,w,reverseState,returned u.unit] at m
  rw [State.onAlgebra_mean,State.onAlgebra_mean,post,state_mean]
  exact m

def totalLoss (d M : ℕ) (δ : ℝ) := 4*sqrt (((2*(M+2)+1)^d : ℕ)*δ)

lemma compare_many (u : Range D U r) (i : I ⊆ Λ) (s : 0 < z)
    (p : 0 ≤ δ) (b : Small (hood Λ I r) (M*z))
    (k : ∀ ⦃Y : Region d⦄ (a : Y ⊆ hood Λ I r), Y.Nonempty → Small Y (2*z) →
      v.loss (reverseState u ω) (a.trans hood_sub) ≤ δ) :
    Within (ω.onAlgebra (D.incl i)) ((post v u).onAlgebra (D.incl i)) (totalLoss d M δ) := by
  apply compare
  have h := cover_loss (ω := reverseState u ω) (v := v) (δ := δ) s
    ((hood Λ I r).image (Grid.index z)) hood_sub (fun x i => mem_image_of_mem _ i)
  refine le_trans (h ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (index_count s b)) p)
  intro Y a c
  rcases Y.eq_empty_or_nonempty with j|j
  · subst Y
    rwa [loss_empty]
  exact k a j c

end Vacuum
end Register
end Gibbs
