import Gibbs.Stack.Bell
import Gibbs.Register.Memory

/-! # The whole auxiliary register has its pure initial state -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Stack
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {N : Op (Patch.Rep Λ)} {W : Op (D.V Λ)}

lemma bank_sees (w : Copy H K (slice d 0)) (h : 1 ≤ s)
    (l : slab H.sites s 2 ⊆ K.sites) :
    Sees (reference K) (bank l).map ((zeroBank d).state H.sites) := by
  have u := divide (m:=1) (k:=1) l
  exact (vacuum w h u.1).pair (vacuum w (by omega) u.2) (pure_purification _)
    (compatible (data u.1) (data u.2))

lemma aux_sees (w : Copy H K (slice d 0)) (h : 1 ≤ s)
    (k : ℕ) (l : slab H.sites s (depth k) ⊆ K.sites) :
    Sees (reference K) (auxiliary k l).map ((memory d k).initial.state H.sites) := by
  induction k with
  | zero => exact vacuum w h l
  | succ k ih =>
    have u := divide (m:=depth k) (k:=2) l
    exact (ih u.1).pair (bank_sees w (by omega) u.2) ((zeroBank d).pure _)
      (compatible (auxiliary k u.1) (bank u.2))

end Gibbs.Stack
