import Gibbs.SwapPath.Invariant

/-! # A disjoint layer of radius m has range at most twice m -/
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

lemma travels (a : Guards B L) : Travels (Layout.data d) (Λ:=H.sites) L (2*m) := by
  intro I i X l
  erw [←Triple.pull_apply a.unit]
  refine (Closed.direct _ _ _).doubled ?_ l
  intro z v Y y
  erw [Triple.pull_apply a.unit Y]
  by_cases h : ∃ u, z ∈ B.area u
  · obtain ⟨u,t⟩ := h
    apply (a.inside u (y.up (singleton_subset_iff.mpr t) _)).up _ hood_sub
    intro w k
    exact mem_hood.mpr ⟨hood_sub (B.around u k),z,v,Direct.each_small _ _ _ z
      (B.around u t) w (B.around u k)⟩
  push Not at h
  have b := a.away y (fun u => disjoint_singleton_right.mpr (h u))
  erw [b]
  exact y.up (singleton_subset_iff.mpr (sub_hood i v)) _

lemma strict (h : Circuit B univ g) (t : ℝ) :
    Range (Layout.data d) (Λ:=H.sites) (g t) (2*m) :=
  ⟨h.unit t,travels (backward h t),travels (onward h t)⟩

lemma commutes (h : Circuit B univ g) (t : ℝ) : Commute (g t) (reference H).mat := by
  have k := congrArg Matrix.conjTranspose (h.fixes t)
  rw [conjTranspose_mul,(reference H).psd.isHermitian.eq] at k
  exact commutes_of_act (h.unit t) (by rw [Rotation.act,h.fixes,k])

end Gibbs.SwapPath
