import Gibbs.Cross.Patch

/-! # Compare the open parent with the full parent summed over the same seeds -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cross
open Insertion CKG CkgGap Double Rows Parent Alignment Register Purity
variable {d R n m s k : ℕ} {Λ X Y S T B : Region d} {M : Sample d}
  {a b c u v x y t r J K L δ ε : ℝ} {V : Interaction d}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A P : Op μ} {H : Energy κ} {Q : Op κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {W : Interaction d} {Z : Region d}
variable {z : Site d} {σ : Axis}
variable {I : Region d} {φ : Op (Bits M.sites) →L[ℂ] ℂ}
variable {ω : Op (Bits S × Bits S) →L[ℂ] ℂ}

omit [Fintype μ] [DecidableEq μ] in
lemma reindex (i : S ⊆ Λ) (h : I ⊆ S) (f : Λ → Op μ) :
    (∑ x ∈ terms Λ I, f x) = ∑ x ∈ terms S I, f ⟨x.val,i x.property⟩ := by
  symm
  refine sum_bij (fun x _ => (⟨x.val,i x.property⟩ : Λ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun x v => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp v).2⟩
  · intro x _ y _ t
    exact Subtype.ext (congrArg (fun a : Λ => a.val) t)
  · intro y k
    have b : y.val ∈ I := (mem_filter.mp k).2
    exact ⟨⟨y.val,h b⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩

lemma Window.compare (q : Window M W T S Z R n s J K ε)
    (i : I ⊆ S) (c : hood M.sites I (s+R+R) ⊆ T) :
    ‖sites q.localSet (region (M.piece q.localSet) I) - region M.energy I‖ ≤
      I.card * (Parent.bound d R J * K * exp (-radiusRate d R J*s)) := by
  rw [region_eq,region_eq,reindex q.localSet i,map_sum,←sum_sub_distrib]
  have := q.pos
  apply sum_terms _ (mul_nonneg (mul_nonneg (bound_nonneg _ _ _) this.le)
    (exp_pos _).le)
  intro x v
  have a := seed_cover (⟨x.val,q.localSet x.property⟩ : M.sites) (mem_filter.mp v).2 (s+R+R)
  exact Movement.site q.movement q.pos q.nonneg q.range q.incident q.localSet x
    ((a.trans c).trans q.inner)

end Gibbs.Cross
