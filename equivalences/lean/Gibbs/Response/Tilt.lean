import Gibbs.Response.Sum

/-! # Representing the tilt by an allowed interaction even for overlapping patches -/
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

structure Tests (Y : Fields Λ I ℓ) : Prop where
  herm : ∀ x, (Y x).IsHermitian
  norm : ∀ x, ‖Y x‖ ≤ 1

def tilt (Y : Fields Λ I ℓ) (t : ℝ) :=
  Assembly.make (fun x : I => patch Λ ℓ x.val) (fun x => (-(t:ℂ)) • Y x)

lemma Tests.hermitian (h : Tests Y) (t : ℝ) : HermitianOn Λ (tilt Y t) := by
  apply Assembly.hermitian
  intro x
  rw [IsHermitian,conjTranspose_smul,(h.herm _).eq,star_neg,Complex.star_def,
    Complex.conj_ofReal]

lemma short (Y : Fields Λ I ℓ) (t : ℝ) : RangeOn Λ (tilt Y t) (2*ℓ) :=
  Assembly.finite_range _ _ (fun _ => range_patch _ _ _) _

lemma Tests.incident (h : Tests Y) (p : 0 ≤ t) (v : ((2*ℓ+1)^d : ℕ)*t ≤ δ) :
    Incident Λ (tilt Y t) δ := by
  have b (x : I) : ‖(-(t:ℂ)) • Y x‖ ≤ t := by
    rw [norm_smul,norm_neg,Complex.norm_of_nonneg p]
    exact mul_le_of_le_one_right p (h.norm _)
  have z : Incident Λ (tilt Y t) (((2*ℓ+1)^d : ℕ)*t) :=
    Assembly.incident _ _ p b (touching I Λ ℓ) Λ
  exact fun x k => (z x k).trans v

lemma evaluation (i : I ⊆ Λ) (Y : Fields Λ I ℓ) (t : ℝ) :
    total Λ (tilt Y t) = (-(t:ℂ)) • combined Y := by
  rw [tilt,Assembly.retain (fun x : I => patch Λ ℓ x.val) (fun x => (-(t:ℂ)) • Y x)
    (fun _ => hood_sub)
    (fun x => nonempty_patch ℓ (i x.prop)),combined,Finset.smul_sum]
  exact sum_congr rfl fun x _ => map_smul _ _ _

lemma Tests.real (h : Tests Y) : (combined Y).IsHermitian := by
  rw [combined,IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun x _ => (embed_hermitian _ (h.herm x)).eq

end Gibbs.Response
