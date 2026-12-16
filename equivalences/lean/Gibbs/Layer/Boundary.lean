import Gibbs.Layer.Identity

/-! # Boundary insensitivity is inherited with the same constants -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

lemma empty (H : Sample d) (i : X ⊆ H.sites) (t : ¬ X.Nonempty) (l : 0 ≤ δ) (r : ℕ) :
    InsensitiveAt H X i r δ := by
  intro E A
  have s := Supported.of_local i A
  have p : Supported ∅ (localOp i A) := s.weaken (by
    intro x h
    exact (t ⟨x,h⟩).elim)
  obtain ⟨z,e⟩ := p.scalar
  rw [e,State.mean_smul,State.mean_one,Exterior.value,smul_kronecker,one_kronecker_one,
    State.mean_smul,State.mean_one,sub_self,norm_zero]
  exact mul_nonneg l (norm_nonneg _)

lemma boundary_at (u : BoundaryAt F k r δ) (l : 0 ≤ δ) (n : ℕ) :
    BoundaryAt (family F n) k r δ := by
  suffices ∀ {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}, H ∈ F → Copy H K φ →
      ∀ U (i : U ⊆ K.sites), Small U (k*r) → InsensitiveAt K U i r δ by
    rintro _ ⟨H,f,φ,w,Q,c,i,rfl⟩ U j _ s
    exact this f (copy w i c) U j s
  intro H K φ f h U i s E A
  obtain ⟨C,g,e⟩ := pullback h i r A
  rw [e E,value h E,test h i A r C e]
  have a : Small (source H φ U) (k*r) := fun x v y b =>
    h.metric.mpr (s _ (in_source.mp v).2 _ (in_source.mp b).2)
  have m : InsensitiveAt H (source H φ U) source_sub r δ := by
    by_cases t : (source H φ U).Nonempty
    · exact u H f _ source_sub t a
    exact empty H _ t l _
  exact (m _ C).trans (mul_le_mul_of_nonneg_left g l)

theorem qualitative (h : Qualitative F) (n : ℕ) : Qualitative (family F n) := by
  intro k δ l
  obtain ⟨r₀,w⟩ := h k δ l
  exact ⟨r₀,fun r p => boundary_at (w r p) l.le n⟩


end Gibbs.Layer
