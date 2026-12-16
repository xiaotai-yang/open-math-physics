import Gibbs.Exchange.Move
import Gibbs.Exchange.Blocks

/-! # First pass on the interaction pairs -/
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

def Rate (H : Sample d) (R : ℕ) (K c : ℝ) : Prop :=
  ∀ {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ]
    {g b : Op H.Space →⋆ₐ[ℂ] Op μ} (v : Together g b), CompactChange.Register g →
    CompactChange.Register b → ∀ {D E : Energy μ} {P : Region d}
    (p : P ⊆ H.sites) {s : ℕ}, R ≤ s → P.Nonempty → Small P (200*s) →
    Change H v p (hood_sub : hood H.sites P (15*s) ⊆ H.sites) D E →
    ∀ X : Op μ, (∀ Y, Commute X (see v (hood_sub : hood H.sites P (6*s) ⊆ H.sites) Y)) →
    X.IsHermitian → ‖X‖ ≤ 1 → ‖D.gibbs.mean X - E.gibbs.mean X‖ ≤ K*exp (-c*s)

lemma rates (w : Bounds F R J) (p : Boundary F) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ H ∈ F, Rate H R K c :=
  clean_layer w p 200

lemma first (k : Rate H R K c) (z : 0 < K) (p : CompactChange.Register g)
    (q : CompactChange.Register b) (h : Background v D L a) (t : HermitianOn H.sites L)
    (i : G ⊆ S) (u : Disjoint T G) (r : Identical H.sites G L H.D) (w : R ≤ s)
    (b₀ : B ⊆ seam H.sites L W) (c₀ : C ⊆ seam H.sites L W) (m : B ⊆ C)
    (e : Clear H.sites G s B (C\B)) (j : T ⊆ H.sites)
    (y : Y.IsHermitian) (n : ‖Y‖ ≤ 1) :
    ‖(stage v D t b₀).gibbs.mean (see v j Y) - (stage v D t c₀).gibbs.mean (see v j Y)‖ ≤
      K*exp (-c*s) := by
  rcases (C\B).eq_empty_or_nonempty with l|l
  · have d := Subset.antisymm m (sdiff_eq_empty_iff_subset.mp l)
    subst C
    rw [sub_self,norm_zero]
    positivity
  obtain ⟨P,P₀,P₁,P₂,P₃,P₄,P₅⟩ := e.patch (sdiff_subset.trans (c₀.trans seam_sub)) l
  have f := move v h t b₀ c₀ m P₀ (P₃.trans i)
    (fun X m n => (r X m n).mono_right P₃) P₄ P₅
  have o := u.mono_right ((hood_mono (by omega : 6*s ≤ 15*s)).trans P₃)
  exact k v p q P₀ w P₁ P₂ f _ (see_disjoint v j hood_sub o Y)
    (embed_hermitian _ y) ((embed_norm _ _).trans n)

end Gibbs.Exchange
