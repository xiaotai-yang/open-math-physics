import Gibbs.Stack.Vacuum
import Gibbs.Refinement.Seed

/-! # Three adjacent registers in the enlarged cube -/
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

abbrev spare (d : ℕ) := (gear d).layout
abbrev buffer (d : ℕ) := (Layout.data d).pair (spare d)
abbrev width (d : ℕ) := 1 + depth (4^d)
abbrev Src (H : Sample d) := slab H.sites 1 (width d)
abbrev Dst (H : Sample d) := slab H.sites (1+width d) (width d)
abbrev Active (H : Sample d) := H.sites.map (slice d 0)

structure Layers (H : Sample d) (K : Sample (d+1)) : Prop where
  copy : Copy H K (slice d 0)
  src : Src H ⊆ K.sites
  dst : Dst H ⊆ K.sites

variable (l : Layers H K)
include l

def Layers.first : Placement (Layout.data d) H.sites K.sites 0 1 :=
  data (by rw [one];exact l.copy.incl)

def Layers.second : Placement (buffer d) H.sites K.sites 1 (width d) :=
  let h := divide (m:=1) (k:=depth (4^d)) l.src
  join (data h.1) (auxiliary (4^d) h.2)

lemma Layers.first_sees : Sees (reference K) l.first.map (reference H) :=
  Idle.active l.copy

lemma Layers.second_sees : Sees (reference K) l.second.map ((origin d).state H.sites) := by
  have u := divide (m:=1) (k:=depth (4^d)) l.src
  exact (vacuum l.copy le_rfl u.1).pair (aux_sees l.copy (by omega) _ u.2)
    ((gear d).initial.pure _) (compatible (data u.1) (auxiliary _ u.2))

lemma Layers.disjoint : Together l.first.map l.second.map := compatible l.first l.second

lemma Layers.read : Sees (reference K) l.disjoint.joint
    ((reference H).prod ((origin d).state H.sites)) :=
  l.first_sees.pair l.second_sees ((origin d).pure _) l.disjoint

end Gibbs.Stack
