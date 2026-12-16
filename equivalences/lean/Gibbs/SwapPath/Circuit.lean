import Gibbs.SwapPath.Support

/-! # Partial products act independently on each chosen edge -/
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

def velocity (B : Network H m) (E : Finset H.sites) := ∑ u ∈ E, kick (B.gate u)

structure Circuit (B : Network H m) (E : Finset H.sites) (g : ℝ → Op (Block H)) : Prop where
  initial : g 0 = 1
  unit : ∀ t, g t ∈ unitary _
  fixes : ∀ t, g t * (reference H).mat = (reference H).mat
  deriv : ∀ t, HasDerivAt g (velocity B E * g t) t
  active : ∀ t u, u ∈ E → ∀ {Y}, Here ((B.around u).trans hood_sub) Y →
    back (g t) Y = back (path (B.gate u) t) Y
  idle : ∀ t {I : Region d} {i : I ⊆ H.sites} {Y}, Here i Y →
    (∀ u ∈ E, Disjoint (B.area u) I) → back (g t) Y = Y

lemma empty (B : Network H m) : Circuit B ∅ (fun _ => 1) where
  initial := rfl
  unit _ := one_mem _
  fixes _ := Matrix.one_mul _
  deriv t := by
    simp only [velocity,sum_empty,Matrix.zero_mul]
    exact hasDerivAt_const t _
  active := by simp
  idle := by intro t I i Y _ _; exact back_one Y

lemma commute (h : u ∉ E) (B : Network H m) (t : ℝ) :
    Commute (path (B.gate u) t) (velocity B E) := by
  apply Commute.sum_right
  intro v b
  exact (path_local (B.localize u) t).commutes (kick_local (B.localize v))
    (B.disjoint (ne_of_mem_of_not_mem b h).symm)

end Gibbs.SwapPath
