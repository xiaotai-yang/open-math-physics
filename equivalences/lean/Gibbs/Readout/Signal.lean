import Gibbs.Readout.Discrepancy

/-! # A positive test for a joint discrepancy on any fixed finite set -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

open Detector Rotation

def Signal (H : Sample d) (i : I ⊆ H.sites) (Q : Region d) (δ C b : ℝ) (A : Op H.Space) :=
  A.PosSemidef ∧ ‖A‖ ≤ 1 ∧ Supported Q A ∧ wt H.target A ≤ b ∧
  ∀ S : Region d, Q ⊆ S → S ⊆ H.sites → ∀ E : Exterior H.sites S,
    trNorm ((reduce i (changed H E)).mat - (reduce i H.target).mat) ≤
      δ + C * wt (changed H E) A

lemma signal (u : Ready F n r t ε) (l : Uniform F (n*(2*r+1)^d) s ε)
    (p : 0 < ε) (q : ε ≤ 1) (m : H ∈ F) (i : I ⊆ H.sites) (o : I.Nonempty) (k : I.card ≤ n)
    (h : 0 < b) (a : 3*ε ≤ b) (v : 0 < C) (e : (Fintype.card (Keys I):ℝ) ≤ C) :
    ∃ A : Op H.Space, Signal H i (hood H.sites I (r+s)) (C*(2*b)) (b⁻¹*(100*C)) (3*ε) A := by
  choose Y y using fun j : Keys I => observe u l p q m i o k (unit j) (contract j)
  let Q := hood H.sites I (r+s)
  have j : Q ⊆ H.sites := hood_sub
  refine ⟨localOp j (score C Y),Recovery.Channel.embed_positive _ (score_pos v Y),
    (localOp_norm _ _).trans (score_bound v e Y fun z => (y z).1), Supported.of_local _ _,
    reference v p e _ _ _ (fun z => (y z).2.1),?_⟩
  intro S a₁ a₂ E
  exact read v e h a i j Y y (E.shrink a₁ a₂)

theorem available (u : Regular F) (g : Gap F) (n : ℕ) (h : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ w : ℕ,
    ∀ H ∈ F, ∀ (I : Region d) (i : I ⊆ H.sites), I.Nonempty → I.card ≤ n →
      ∃ A : Op H.Space, Signal H i (hood H.sites I w) δ C η A := by
  obtain ⟨R,J,z⟩ := u
  let B : ℝ := 4^n
  let b := δ/(B*2)
  have p : 0 < B := by unfold B; positivity
  have j : 0 < b := by unfold b; positivity
  refine ⟨b⁻¹*(100*B),by positivity,?_⟩
  intro η a
  let ε := min 1 (min (b/3) (η/3))
  have q : 0 < ε := by unfold ε;positivity
  obtain ⟨r,t,y⟩ := ready z g n q
  obtain ⟨s,l⟩ := uniform z (n*(2*r+1)^d) q
  refine ⟨r+s,?_⟩
  intro H m I i o k
  have e := min_le_left 1 (min (b/3) (η/3))
  have d : 3*ε ≤ min b η := by
    simp only [le_min_iff]
    exact ⟨(le_div_iff₀' (by norm_num : (0:ℝ) < 3)).mp
      ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀' (by norm_num : (0:ℝ) < 3)).mp
      ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨A,f,j₁,j₂,j₃,j₄⟩ := signal y l q e m i o k j (d.trans (min_le_left _ _)) p (size k)
  have r' : B*(2*b) = δ := by unfold b; field_simp
  rw [r'] at j₄
  exact ⟨A,f,j₁,j₂,j₃.trans (d.trans (min_le_right _ _)),j₄⟩

end Gibbs.Readout

