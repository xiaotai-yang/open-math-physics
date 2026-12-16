import Gibbs.DecaySpace.Jump

/-! # A local observable tested against any individual lifted seed -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.DecaySpace
open Alignment Double CKG Register Direct Sandwich Weight Reach
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {A B : Op (G.V Λ)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

open FinitePatch CompactChange
def mass (r : ℝ) := 1 + ∫ u, envelope r u

lemma below (r : ℝ) : (∫ u, envelope r u) ≤ mass r := le_add_of_nonneg_left zero_le_one

lemma mass_pos (r : ℝ) : 0 < mass r :=
  add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun u => (Reach.pos r u).le)

def bound (p q : ℕ) (r a b : ℝ) :=
  (2*(6*a*mass r)+1)*fee (need p q) b a

lemma bound_pos (h : 0 < a) (k : 0 < b) (p q : ℕ) (r : ℝ) :
    0 < bound p q r a b := by
  have := mass_pos r
  exact mul_pos (by positivity) (fee_pos _ k h)

theorem seed (e : Estimates F (need p q) r a) (k : 0 < b) (i : H ∈ F)
    {M : Op (Block H)} (h : Tiny (Layout.data d) x (need p q) b M)
    (y : H.sites) (j : Axis) :
    Tiny (Layout.data d) x p (bound p q r a b * Weight.w q x y.val)
      (Synthesis.lifted H.energy (onsite H.sites (y,j)) M) := by
  have w := w_pos q x y.val
  have m := mass_pos r
  have u := fee_pos (need p q) k e.coef
  have t := e.coef
  let K := 6*a*(fee (need p q) b a * Weight.w q x y.val)
  have n : 0 < K := by unfold K;positivity
  have v : (∫ u, K * envelope r u) ≤ K * mass r := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (below r) n.le
  have l := Reach.integrate ((integral_change H.energy (onsite H.sites (y,j)) M).1)
    ((Reach.finite e.rate).const_mul K) (mul_pos n m) v
    (fun u => gain h (e.jump i y j u) t k e.rate)
  have f := bracket (p:=p) (q:=p+q) h (Moment.star (e.loss i y j))
  rw [action _ (onsite_hermitian _ _)]
  apply Moment.mono (sub l f)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (w_le (Nat.le_add_left q p) _ _) u.le)).trans_eq ?_
  unfold bound K
  ring


end Gibbs.DecaySpace
