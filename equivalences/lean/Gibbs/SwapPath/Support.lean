import Gibbs.SwapPath.Derivative

/-! # Uniform support and spatial moments for the generators -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SwapPath
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Pairs
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {R : Op μ} {t : ℝ} {B : Network H m} {u v : H.sites} {E : Finset H.sites}
  {L : Op (Block H)} {O : Op (D.V Λ)} {g : ℝ → Op (Block H)}

lemma negative_local (l : Local D i O) : Local D i (neg O) :=
  Shell.scale (Shell.difference (Stack.identity _ _) l) _

lemma kick_local (l : Local D i O) : Local D i (kick O) := Shell.scale (negative_local l) _

lemma path_local (l : Local D i O) (t : ℝ) : Local D i (path O t) :=
  (Shell.difference (Stack.identity _ _) (negative_local l)).add (Shell.scale (negative_local l) _)

def price (m p : ℕ) : ℝ := 2*((m+1:ℕ):ℝ)^p

lemma price_pos (m p : ℕ) : 0 < price m p := by unfold price;positivity

lemma local_tiny (l : Local D (hood_sub : Direct.each Λ m x ⊆ Λ) O) (h : ‖O‖ ≤ 2)
    (p : ℕ) : Sandwich.Tiny D x p (price m p) O := by
  apply Sandwich.tiny (Nat.succ_pos m)
    (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((m+1:ℕ):ℝ)^p))
  intro r k
  refine ⟨O,l.up (hood_mono (by omega)) _,?_⟩
  rw [sub_self,norm_zero,zero_mul]
  exact (price_pos _ _).le

lemma direction (B : Network H m) (p : ℕ) (u : H.sites) :
    Sandwich.Tiny (Layout.data d) u.val p (price m p) (kick (B.gate u)) :=
  local_tiny ((kick_local (B.localize u)).up (B.around u) _)
    (speed (projection (B.unit u) (B.herm u))) p

end Gibbs.SwapPath
