import Gibbs.Exchange.Forward

/-! # Second pass by reversing all seam choices -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
  {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ]
  {H : Sample d} {F : Family d}
variable {g b : Op H.Space →⋆ₐ[ℂ] Op μ} (v : Together g b)
  {D : Energy μ} {a : S ⊆ H.sites} {L : Interaction d} {B C : Finset (Region d)}
variable {G : Region d} {j : T ⊆ H.sites} {Y : Op (Twin T)}

lemma reflected (h : Background v D L a) (m : W ⊆ S) (t : HermitianOn H.sites L)
    (k : B ⊆ seam H.sites L W) (j : T ⊆ H.sites) (Y : Op (Twin T)) :
    (stage v D t (sdiff_subset : seam H.sites L W\B ⊆ seam H.sites L W)).gibbs.mean
      (see v j (Patch.flip T W Y)) = (stage v D t k).gibbs.mean (see v j Y) := by
  rw [←transform_local]
  exact preserves (switch_unit v W) (transform_stage v h m t k).symm _

lemma reverse_sets {E : Finset (Region d)} (k : C ⊆ E) (_p : B ⊆ C) :
    (E\B)\(E\C) = C\B := by
  ext X
  simp only [mem_sdiff]
  exact ⟨fun h => ⟨not_not.mp (fun l => h.2 ⟨h.1.1,l⟩),h.1.2⟩,
    fun h => ⟨⟨k h.1,h.2⟩,fun l => l.2 h.1⟩⟩

lemma second (k : Rate H R K c) (z : 0 < K) (p : CompactChange.Register g)
    (q : CompactChange.Register b) (h : Background v D L a) (t : HermitianOn H.sites L)
    (i : G ⊆ S) (u : Disjoint T G) (r : Identical H.sites G L H.D) (w : R ≤ s)
    (d₀ : W ⊆ S) (b₀ : B ⊆ seam H.sites L W) (c₀ : C ⊆ seam H.sites L W) (m : B ⊆ C)
    (e : Clear H.sites G s (seam H.sites L W\C) (C\B)) (j : T ⊆ H.sites)
    (y : Y.IsHermitian) (n : ‖Y‖ ≤ 1) :
    ‖(stage v D t b₀).gibbs.mean (see v j Y) - (stage v D t c₀).gibbs.mean (see v j Y)‖ ≤
      K*exp (-c*s) := by
  rw [← reflected v h d₀ t b₀,← reflected v h d₀ t c₀,norm_sub_rev]
  apply first v k z p q h t i u r w _ _ (sdiff_subset_sdiff (Subset.refl _) m)
    _ j (embed_hermitian _ y) ((embed_norm _ _).trans n)
  rwa [reverse_sets c₀ m]

end Gibbs.Exchange
