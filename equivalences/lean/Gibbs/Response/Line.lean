import Gibbs.Response.Tilt

/-! # The uniform variance estimate persists along every sufficiently short tilt -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Response
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ W t : ℝ} {D K : Energy μ}
variable [Nonempty μ]
variable {x y : Site d} {U V : Region d} {i : I ⊆ Λ}
variable {Y : Fields Λ I ℓ}

variable {Y₁ : Fields H.sites I ℓ} {i₁ : I ⊆ H.sites}

def moved (H : Sample d) {Y₁ : Fields H.sites I ℓ} (h : Tests Y₁) (t : ℝ) :=
  H.change (tilt Y₁ t) (h.hermitian t)

lemma moved_energy (i : I ⊆ H.sites) (h : Tests Y₁) (t : ℝ) :
    (moved H h t).energy.mat = H.energy.mat + (-(t:ℂ)) • combined Y₁ := by
  exact (H.change_energy _ _).trans (congrArg (H.energy.mat + ·) (evaluation i Y₁ t))

lemma permitted (m : H ∈ F) (h : Tests Y₁) (p : 0 ≤ u)
    (v : ((2*ℓ+1)^d : ℕ)*u ≤ δ) :
    moved H h u ∈ perturb F (2*ℓ) δ :=
  ⟨H,m,_,h.hermitian u,short _ _,h.incident p v,rfl⟩

lemma valid (m : H ∈ F) (i : I ⊆ H.sites) (h : Tests Y₁) (p : 0 < t)
    (v : ((2*ℓ+1)^d : ℕ)*t ≤ δ) (b : Extensive (perturb F (2*ℓ) δ) ℓ W) :
    Segment (fun u => (moved H h u).energy) (combined Y₁) (W*I.card) t := by
  refine ⟨h.real,p,?_,?_⟩
  · intro x y
    refine (congrArg₂ (fun A B : Op H.Space => A-B)
      (moved_energy i h x) (moved_energy i h y)).trans ?_
    rw [add_sub_add_left_eq_sub,← sub_smul,Complex.ofReal_sub,neg_sub_neg]
  · intro x r k
    have z := permitted m h r
      ((mul_le_mul_of_nonneg_left k (Nat.cast_nonneg ((2*ℓ+1)^d))).trans v)
    exact b _ z I i Y₁ h.norm

end Gibbs.Response
