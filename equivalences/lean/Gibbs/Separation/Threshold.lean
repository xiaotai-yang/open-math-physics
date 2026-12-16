import Gibbs.Separation.Joint

/-! # One uniform linear cost threshold for all joint interior observables -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Separation
open Contraction Recovery Planar
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ : ℝ}
variable {ω : State κ} {M : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {G P : Op ι}
variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {j : Op ι₁ →⋆ₐ[ℂ] Op ι₂} {k : Op ι₂ →⋆ₐ[ℂ] Op κ}

open Filter

def Budget (H : Sample d) (I : Region d) (r s : ℕ) (b : ℝ) :=
  ∀ E : Exterior H.sites (hood H.sites I s),
    ∃ σ : State H.Space, Extends H E (annulus_sub.trans hood_sub :
      annulus H.sites I r ⊆ H.sites) σ ∧ σ.entropy H.target + 2 ≤ b*r

lemma full (B : Exterior H.sites S) (X : Op H.Space)
    (h : S = H.sites) (e : 0 < ε) :
    ‖B.value H.energy X - H.target.mean X‖ ≤ ε := by
  subst S
  rw [whole_value,Sample.target,sub_self,norm_zero]
  exact e.le

lemma threshold (b : Bounds F R J) (k : Clusters F) (α : ℕ) (e : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ r : ℕ in atTop, ∀ H ∈ F, ∀ (I : Region d) (i : I ⊆ H.sites),
      I.Nonempty → Small I (α*r) → ∀ s ≥ 4*r, Budget H I r s β →
      InsensitiveAt H I i s ε := by
  obtain ⟨C,c,p,q,h⟩ := covariant k
  obtain ⟨K,a,o,t,j⟩ := decay b α p q
  obtain ⟨β,w,z⟩ := tune o t e
  refine ⟨β,w,?_⟩
  filter_upwards [z] with r l H m I i n y s v u
  obtain ⟨δ,x,d₁,d₂,d₃⟩ := l
  apply (insensitive_iff_trace H i s ε).mpr
  intro E
  apply distance_tests
  intro X g f
  rw [Exterior.reduced_mean,reduce_mean]
  let B := E.shrink (hood_mono v) hood_sub
  rw [← E.shrink_value H.energy (hood_mono v) hood_sub]
  rcases (H.sites \ hood H.sites I (4*r)).eq_empty_or_nonempty with a₀|a₀
  · exact full (H := H) B _ (Subset.antisymm hood_sub (sdiff_eq_empty_iff_subset.mp a₀)) e
  obtain ⟨σ,σ₁,σ₂⟩ := u E
  rw [d₂] at σ₂
  have V : Extends H B (annulus_sub.trans hood_sub :
      annulus H.sites I r ⊆ H.sites) σ := fun Y => (σ₁ Y).trans
        (E.shrink_value H.energy (hood_mono v) hood_sub _).symm
  have v₀ := shell b m i a₀ B V x d₁ (a := ε/8) σ₂ g f
    (u := price H I C c r) (fun _ => annular_covariance h m p i n f)
  refine v₀.trans (le_trans ?_ d₃)
  gcongr
  exact j H m I r i n y

end Gibbs.Separation
