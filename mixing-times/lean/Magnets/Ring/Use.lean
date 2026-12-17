import Magnets.Ring.Bounds

/-! # Applying the test to the physical Gibbs state -/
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

lemma Influence.admissible (p : Influence D.gibbs x₀ a n b₀ κ)
    (v : b₀ ∈ Set.Icc (0:ℝ) 1) (k : 0 ≤ κ) (h : Q.PosSemidef)
    (c : Central (ball x₀.val (6*n)) Q) (t : |τ| ≤ 1) (l : 0 ≤ ε) :
    Admissible D x₀.val n (influenceTest x₀ a b₀ τ * Q)
      (2*b₀*(D.gibbs.mean Q).re + 3*κ*‖Q‖) ((κ+2*ε)*‖Q‖) ε := by
  have r := central_mono c (ball_step x₀.val (by omega : n ≤ 6*n))
  have m : (influenceTest x₀ a b₀ τ * Q).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,h.isHermitian.eq,(center_herm _ _ _ _).eq,
      (center_comm r _ _ _).eq]
  have g := central_product (cuff_silent x₀ a n b₀ τ) (central_mono c cuff_in)
  have b := v.1
  have y := (Complex.nonneg_iff.mp (D.gibbs.mean_nonneg h)).1
  refine ⟨g,m,?_,?_,by positivity,by positivity,?_⟩
  · intro j f w
    rw [turn_mul,central_spin w c,spin_center w _ rfl,zero_smul,smul_zero,zero_mul,mul_zero,
      add_zero]
  · have e := (p.debt k h c t).control (by positivity) (insert_real _ m g cuff_sub)
      (η:=2*b₀*(D.gibbs.mean Q).re + κ*‖Q‖) (by positivity) (by
        rw [insert_eq,map_one,mul_one]
        exact (influence_direct p h r t).2)
    rw [show 2*b₀*(D.gibbs.mean Q).re + 3*κ*‖Q‖ =
      2*b₀*(D.gibbs.mean Q).re + κ*‖Q‖ + 2*(κ*‖Q‖) by ring]
    refine ⟨e.1,fun B => le_trans ?_ (e.2 B)⟩
    exact neg_le_neg (by gcongr; linarith)
  · have w := (norm_mul_le (influenceTest x₀ a b₀ τ) Q).trans
      (mul_le_mul_of_nonneg_right (center_norm _ _ v t) (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left w l,mul_nonneg k (norm_nonneg Q)]

end Magnets.Ward
