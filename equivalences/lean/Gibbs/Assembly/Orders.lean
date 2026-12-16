import Gibbs.SwapPath.Delivery
import Gibbs.Cascade.Stage

/-! # One order of spatial decay for all the estimates -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Assembly
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Pairs SwapPath
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {R : Op μ} {t : ℝ} {B : Network H m} {u v : H.sites} {E : Finset H.sites}
  {L : Op (Block H)} {O : Op (D.V Λ)} {g : ℝ → Op (Block H)}
variable {Z : Op (Block H)} {A₀ : H.sites → Op (Block H)} {r₀ N : ℕ}
  {s₀ : ℝ} {V : Op (Block H × (Stack.spare d).V H.sites)} {τ : State ((Stack.spare d).V H.sites)}

structure Enough (d p q n : ℕ) : Prop where
  jump : Skew.demand d p q ≤ n
  coefficient : FirstOrder.index d p q ≤ n
  reverse : Scatter.demand d p q ≤ n
  interior : Turn.level d ≤ n

lemma enough (d p q : ℕ) : ∃ n, Enough d p q n := by
  let f := Skew.demand d p q
  let l := FirstOrder.index d p q
  let v := Scatter.demand d p q
  let w := Turn.level d
  refine ⟨f+l+v+w,?_⟩
  exact ⟨show f ≤ _ by omega,show l ≤ _ by omega,show v ≤ _ by omega,show w ≤ _ by omega⟩

structure Controlled (H : Sample d) (Z : Op (Block H)) (n : ℕ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  moves : Cascade.Both (Layout.data d) (Λ:=H.sites) Z n a
  fixes : Commute Z (reference H).mat

lemma Controlled.unit (y : Controlled H Z n a) : Z ∈ unitary _ := y.moves.unit

lemma Controlled.compose (y : Controlled H Z n a) (w : Controlled H L n b) :
    Controlled H (Z*L) n (a*b) :=
  ⟨mul_nonneg y.nonneg w.nonneg,y.moves.compose w.moves,y.fixes.mul_left w.fixes⟩

end Gibbs.Assembly
