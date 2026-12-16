import Gibbs.Pairs.Cell

/-! # A doubled spin can be moved to any distinct idle site -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pairs
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {ρ : State μ} {τ : State ι} {σ : State κ}
  {f g : Op ι →⋆ₐ[ℂ] Op μ} {u v : K.sites} {w : Site (d+1)}

lemma apart (h : u ≠ v) : Together (spin u) (spin v) := by
  intro A B
  exact (support u A).commutes (support v B)
    (disjoint_singleton.mpr (mt Subtype.ext h))

def swap (h : u ≠ v) : Op (Block K) := (apart h).joint (exchange _)

lemma swap_unit (h : u ≠ v) : swap h ∈ unitary _ := map_unitary _ unit

lemma swap_herm (h : u ≠ v) : (swap h)ᴴ = swap h := by
  rw [swap,←embed_star,hermitian]

lemma swap_fixed (l : Layers H K) (h : u ≠ v)
    (a : u.val ∈ rest H K (slice d 0)) (b : v.val ∈ rest H K (slice d 0)) :
    swap h * (reference K).mat = (reference K).mat :=
  captured (apart h) (pure_purification _) (reads l a) (reads l b)

lemma swap_local (h : u ≠ v) (i : S ⊆ K.sites) (a : u.val ∈ S) (b : v.val ∈ S) :
    Here i (swap h) :=
  localize (apart h) (fun X => (support u X).up (singleton_subset_iff.mpr a) i)
    (fun X => (support v X).up (singleton_subset_iff.mpr b) i) _

lemma swap_move (h : u ≠ v) {X : Op (Block K)}
    (t : Here (singleton_subset_iff.mpr u.property) X) :
    Here (singleton_subset_iff.mpr v.property) (back (swap h) X) := by
  obtain ⟨A,rfl⟩ := full u t
  rw [swap,flip]
  exact support v A

end Gibbs.Pairs
