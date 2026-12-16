import Gibbs.Assembly.Orders

/-! # All three endpoint bounds and the bound along the route -/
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

lemma Controlled.turn (h : Controlled H Z n a) (k : r ≤ n) (v : Z ∈ unitary _) :
    Scatter.Localizes H (Triple.turn v) r a := by
  refine ⟨h.nonneg,?_,?_⟩
  · rw [Triple.turn_apply,Rotation.act_idle v h.fixes]
  intro x b X t
  exact h.moves.turn k t

lemma Controlled.pull (h : Controlled H Z n a) (k : r ≤ n) (v : Z ∈ unitary _) :
    Scatter.Localizes H (Triple.pull v) r a := by
  refine ⟨h.nonneg,?_,?_⟩
  · rw [Triple.pull_apply,back_fixed v h.fixes]
  intro x b X t
  exact h.moves.pull k t

lemma Controlled.locality (h : Controlled H Z n a) (k : Enough d p q n) (v : Z ∈ unitary _) :
    Scatter.Local H v p q a :=
  ⟨h.turn k.jump v,h.turn k.coefficient v,h.pull k.reverse v⟩

lemma Controlled.preserves (h : Controlled H Z n a) (k : Enough d p q n) (v : Z ∈ unitary _) :
    Turn.Preserves H v (Turn.level d) a := by
  refine ⟨h.nonneg,(h.turn k.interior v).fixed,?_⟩
  intro x b X t
  exact h.moves.pull k.interior t

end Gibbs.Assembly
