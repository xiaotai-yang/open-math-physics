import Gibbs.Separation.Empty
import Gibbs.Contraction.Trace

/-! # A cost on the inner annulus suffices for a test on the entire interior -/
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

def Extends (H : Sample d) (B : Exterior H.sites S) (t : T ⊆ H.sites)
    (σ : State H.Space) :=
  ∀ Y, σ.mean (localOp t Y) = B.value H.energy (localOp t Y)

lemma Extends.smaller {B : Exterior H.sites S} {t : T ⊆ H.sites} {σ : State H.Space}
    (h : Extends H B t σ) (j : I ⊆ T) : Extends H B (j.trans t) σ := by
  intro Y
  simpa only [localOp_trans] using h (localOp j Y)

lemma shell (b : Bounds F R J) (m : H ∈ F) (i : I ⊆ H.sites)
    (y : (H.sites \ hood H.sites I (4*r)).Nonempty)
    (B : Exterior H.sites (hood H.sites I (4*r))) {σ : State H.Space}
    (e : Extends H B (annulus_sub.trans hood_sub :
      annulus H.sites I r ⊆ H.sites) σ)
    (p : 0 < δ) (a₁ : 0 < -log δ)
    (j₁ : σ.entropy H.target + 2 ≤ a*(-log δ))
    {X : Op (Bits I)} (x : X.IsHermitian) (n : ‖X‖ ≤ 1)
    (d₁ : ∀ P, Effect P →
      ‖covariance H.target (localOp i X) (localOp (annulus_sub.trans hood_sub :
        annulus H.sites I r ⊆ H.sites) P)‖ ≤ u) :
    ‖B.value H.energy (localOp i X) - H.target.mean (localOp i X)‖ ≤
      2*((u+predictionError H I R J r)/δ+a+δ) := by
  have w : Disjoint I (H.sites \ hood H.sites I (4*r)) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (sub_hood i h)
  have o : Disjoint I (annulus H.sites I r) :=
    Disjoint.mono_left (sub_hood i : I ⊆ hood H.sites I (3*r)) annulus_off.symm
  obtain ⟨E,V,z,v,h⟩ := branches (H := H) hood_sub B
  obtain ⟨L,l⟩ := recover_in b m hood_sub y outside_sub sdiff_subset from_outside E
  have t := marker_kept (outside_sub (I := I) (r := r) (Λ := H.sites)) sdiff_subset V
  have g : Signal (localOp (annulus_sub.trans hood_sub :
      annulus H.sites I r ⊆ H.sites)) (localOp i X) :=
    ⟨embed_hermitian (localOp i) x,(localOp_norm i X).trans n,localOp_disjoint i _ o X⟩
  have c := σ.covered_of_faithful H.target H.faithful
  have j := outside_sub (I := I) (r := r) (Λ := H.sites)
  have h₁ := keep_layer (m := E.m) j sdiff_subset
  have h₂ := interior_remote (m := E.m) i j sdiff_subset w X
  have h₃ := local_bound (g := localOp (annulus_sub.trans hood_sub :
    annulus H.sites I r ⊆ H.sites)) h (E.energy H.energy).faithful h₁
    L l t z v g h₂ d₁ p a₁ c (fun Y => (e Y).trans (changed_mean _ _ _).symm) j₁
  rw [changed_mean] at h₃
  exact h₃

end Gibbs.Separation
