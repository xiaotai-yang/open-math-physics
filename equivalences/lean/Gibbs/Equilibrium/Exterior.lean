import Gibbs.Equilibrium.Orbit

/-! # The center and the correction both commute with the patch algebra -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery CkgGap Double
namespace Equilibrium

variable {μ κ α : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype α] {A B M L : Op μ} {ρ σ : State μ} {X : α → Op μ} {t δ : ℝ}
variable {γ : Type} [DecidableEq γ] {Λ S T : Finset γ}
  {P V : Op (Bits Λ)} {x : Λ}

variable {U : α → Op (Bits Λ)}

lemma central_sub (h : Central S P) (k : Central S V) : Central S (P-V) :=
  fun x j => ⟨(h x j).1.sub_left (k x j).1,(h x j).2.sub_left (k x j).2⟩

lemma central_square (h : Central S P) : Central S (P*P) :=
  fun x j => ⟨(h x j).1.mul_left (h x j).1,(h x j).2.mul_left (h x j).2⟩

lemma central_penalty (g : ∀ i, U i ∈ unitary _)
    (a : ∀ A, Central S (∑ i, U i * A * (U i)ᴴ))
    (p : Central S V) (b : Centered (fun i => orbit (U i) P) V) (t : ℝ) :
    Central S (penalize V (variance (fun i => orbit (U i) P) V) t) := by
  apply central_sub p
  apply central_smul
  rw [b.identity]
  apply central_sub _ (central_smul (central_square p) _)
  simp only [fun i => orbit_mul (g i) P]
  exact a _

lemma orbit_control (D : Energy (Bits Λ)) (ρ : State (Bits Λ)) (v : ρ.Faithful)
    [Nonempty α] (g : ∀ i, U i ∈ unitary _) (b : ∀ i, (U i).IsHermitian)
    (u : ∃ i, U i = 1) (a : ∀ A, Central S (∑ i, U i * A * (U i)ᴴ))
    (q : ∀ i, matHsNorm ((residual D ρ*U i-U i*residual D ρ)*ρ.eval sqrt) ≤ δ)
    (ht : 0 < t) (m : (Fintype.card α:ℝ) * δ^2 ≤ t^2) :
    ∃ K : Energy (Bits Λ), Central S (K.mat-D.mat) ∧
      ρ.entropy K.gibbs + K.gibbs.entropy ρ ≤ 2*t ∧ Within ρ K.gibbs (2*sqrt t) := by
  let X := fun i => orbit (U i) (residual D ρ)
  let M := (Fintype.card α : ℂ)⁻¹ • ∑ i, X i
  have h : ∀ i, (X i).IsHermitian := fun i => orbit_real (residual_real _ _) _
  have j : Central S M := central_smul (a _) _
  have r := centered_mean X
  obtain ⟨i,z⟩ := u
  have e : X i = residual D ρ := by simp [X,z,orbit]
  have k := (variance_input ρ (residual_real D ρ) U g b q).trans m
  obtain ⟨K,w,y,o⟩ := exterior_energy D v ht h (average_herm h) r ⟨i,e⟩ k
  refine ⟨K,?_,y,o⟩
  rw [w,sub_right_comm,sub_self,zero_sub,←neg_one_smul ℂ]
  exact central_smul (central_penalty g a j r _) _

end Equilibrium
end Gibbs
