import Magnets.Ring.Response

/-! # Comparing a single spin with arbitrary positive remote effects -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}
variable {p : Isotropic D R J E j} {W : Finset E}
variable {o : Site 2} {N : ℕ}
open scoped ComplexOrder MatrixOrder
variable {X : Stream (cuff Λ o n)} {i : S ⊆ Λ} {b₀ κ τ η : ℝ} {ρ : State (Bits Λ)}
variable {x₀ : Λ}

def Influence (ρ : State (Bits Λ)) (x : Λ) (a : Axis) (n : ℕ) (b κ : ℝ) :=
  ∀ Q : Op (Bits Λ), Q.PosSemidef → Central (ball x.val n) Q →
    |(ρ.mean (onsite Λ (x,a)*Q)).re| ≤ b*(ρ.mean Q).re + κ*‖Q‖

def influenceTest (x : Λ) (a : Axis) (b τ : ℝ) :=
  (b:ℂ) • (1:Op (Bits Λ)) + (τ:ℂ) • onsite Λ (x,a)

lemma center_herm (x : Λ) (a : Axis) (b τ : ℝ) :
    (influenceTest x a b τ).IsHermitian := by
  simp only [IsHermitian,influenceTest,conjTranspose_add,conjTranspose_smul,
    conjTranspose_one,(onsite_hermitian _ _).eq,Complex.star_def,Complex.conj_ofReal]

lemma center_support (x : Λ) (a : Axis) (b τ : ℝ) :
    Supported {x.val} (influenceTest x a b τ) :=
  ((Supported.one _).cmul _).plus ((Supported.onsite x (mem_singleton_self _) _).cmul _)

lemma center_norm (x : Λ) (a : Axis) (b : b₀ ∈ Set.Icc (0:ℝ) 1) (t : |τ| ≤ 1) :
    ‖influenceTest x a b₀ τ‖ ≤ 2 := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_one,onsite_norm,mul_one,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg b.1,Real.norm_eq_abs]
  linarith [b.2]

lemma center_comm (c : Central (ball x₀.val n) Q) (a : Axis) (b τ : ℝ) :
    Commute Q (influenceTest x₀ a b τ) :=
  ((Commute.one_right _).smul_right _).add_right
    ((all_axis x₀ (c x₀ (mem_ball.mpr (near_self _ _))) _).smul_right _)

lemma center_mean (ρ : State (Bits Λ)) (x : Λ) (a : Axis) (Q : Op (Bits Λ)) (b τ : ℝ) :
    (ρ.mean (influenceTest x a b τ * Q)).re =
      b*(ρ.mean Q).re + τ*(ρ.mean (onsite Λ (x,a)*Q)).re := by
  simp only [influenceTest,Matrix.add_mul,Matrix.smul_mul,one_mul,
    State.mean_add,State.mean_smul,Complex.add_re,Complex.re_ofReal_mul]

lemma influence_initial (ρ : State (Bits Λ)) (x : Λ) (a : Axis) (n : ℕ) :
    Influence ρ x a n 1 0 := by
  intro Q h c
  have t : ∀ τ : ℝ, |τ| = 1 → 0 ≤ (ρ.mean (influenceTest x a 1 τ * Q)).re := by
    intro τ u
    have l : (-(τ:ℂ) • onsite Λ (x,a)).IsHermitian := by
      simp only [IsHermitian,conjTranspose_smul,(onsite_hermitian _ _).eq,
        Complex.star_def,map_neg,Complex.conj_ofReal]
    have z := shift_positive l
    rw [norm_smul,onsite_norm,mul_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,u,
      neg_smul,sub_neg_eq_add] at z
    exact (Complex.nonneg_iff.mp (ρ.mean_nonneg
      (positive_product z h (center_comm c a 1 τ).symm))).1
  have g := t 1 (by simp)
  have r := t (-1) (by simp)
  rw [center_mean] at g r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma influence_direct (p : Influence ρ x₀ a n b₀ κ) (h : Q.PosSemidef)
    (c : Central (ball x₀.val n) Q) (t : |τ| ≤ 1) :
    -(κ*‖Q‖) ≤ (ρ.mean (influenceTest x₀ a b₀ τ * Q)).re ∧
    (ρ.mean (influenceTest x₀ a b₀ τ * Q)).re ≤ 2*b₀*(ρ.mean Q).re + κ*‖Q‖ := by
  have w := p Q h c
  have g := abs_le.mp ((abs_mul τ _).le.trans
    ((mul_le_of_le_one_left (abs_nonneg _) t).trans w))
  rw [center_mean]
  constructor <;> linarith only [g.1,g.2]

end Magnets.Ward
