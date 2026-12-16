import Gibbs.Response.All

/-! # Robust clustering gives a pressure bound uniform in the sample -/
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

def ResponseAt (F : Family d) (ℓ : ℕ) (C δ : ℝ) :=
  ∀ H ∈ F, ∀ I : Region d, I ⊆ H.sites → ∀ σ : State H.Space, ∀ t : ℝ, 0 < t → t ≤ δ →
    ∑ x ∈ I, discrepancy ℓ σ H.target x ≤ σ.entropy H.target / t + C*t*I.card

lemma bound (m : H ∈ F) (i : I ⊆ H.sites) (σ : State H.Space) (p : 0 < t)
    (v : ((2*ℓ+1)^d : ℕ)*t ≤ δ) (b : Extensive (perturb F (2*ℓ) δ) ℓ W) :
    ∑ x ∈ I, discrepancy ℓ σ H.target x ≤ σ.entropy H.target / t + (4*W)*t*I.card := by
  obtain ⟨Y,h,k⟩ := simultaneous I ℓ σ H.target
  rw [k]
  have q := (valid m i h p v b).compare σ
  have a : (moved H h 0).energy.mat = H.energy.mat := by
    rw [moved_energy i h,Complex.ofReal_zero,neg_zero,zero_smul,add_zero]
  have r := H.energy.mean_eq_of_mat_eq a (combined Y)
  have w := State.entropy_congr (ρ := σ) (σ := σ) rfl (Energy.gibbs_congr a)
  change (σ.mean (combined Y)).re -
    ((moved H h 0).energy.gibbs.mean (combined Y)).re ≤
    σ.entropy (moved H h 0).energy.gibbs / t + 4*t*(W*I.card) at q
  unfold Sample.target
  rw [← r,← w,show 4*W*t*I.card = 4*t*(W*I.card) by ring]
  exact q

theorem _root_.Gibbs.Robust.response (h : Robust F) (ℓ : ℕ) :
    ∃ C δ, 0 < C ∧ 0 < δ ∧ ResponseAt F ℓ C δ := by
  obtain ⟨a,p,k⟩ := h (2*ℓ)
  obtain ⟨W,q,j⟩ := extensive k ℓ
  let n : ℕ := (2*ℓ+1)^d
  have u : 0 < (n:ℝ) := by unfold n; positivity
  refine ⟨4*W,a/n,by positivity,by positivity,?_⟩
  intro H m I i σ t y w
  exact bound m i σ y ((le_div_iff₀' u).mp w) j

end Gibbs.Response
