import Gibbs.SwapPath.Range

/-! # At the endpoint, every observable on the second register lives on the third -/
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

variable {l : Layers H K} {f : ℝ → Op (Block K)}

lemma delivers (h : Circuit (matching l) univ f) : Delivers l (f (π/2)) := by
  intro X a
  erw [←Triple.pull_apply (h.unit (π/2))]
  refine (Closed.direct _ _ _).doubled ?_ a
  intro z b Y y
  let u : K.sites := ⟨z,l.src b⟩
  have g : z ∈ (matching l).area u := mem_edge.mpr ⟨b,.inl rfl⟩
  have t := h.active (π/2) u (mem_univ _) (y.up (singleton_subset_iff.mpr g) _)
  rw [finish] at t
  erw [Triple.pull_apply,t]
  exact carry (u:=u) l b y

theorem terminal (h : Circuit (matching l) univ f)
    {V : Op (Block H × (Stack.spare d).V H.sites)} (v : V ∈ unitary _)
    (u : l.flip V * f (π/2) * l.flip V ∈ unitary _) :
    Idle.Sends l.copy.incl u :=
  l.sends v (delivers h) u

end Gibbs.SwapPath
