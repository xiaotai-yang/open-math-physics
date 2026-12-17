import Magnets.Ring.Use

/-! # The spin-one Casimir equals two -/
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

lemma second_center (c : Central (ball x₀.val (6*n)) Q) (v : 0 < n)
    (a : Axis) (b τ : ℝ) :
    secondAt x₀.val n a (influenceTest x₀ a b τ * Q) = 0 := by
  have w := macro_window v x₀.val
  rw [secondAt,turn_mul,central_spin w c,spin_center w _ rfl,turn_comm (Commute.refl _),
    map_zero,smul_zero,smul_zero,zero_mul,mul_zero,add_zero,turn_zeroR]

lemma Frame.second_center (e : Frame a b c z) (q : Central (ball x₀.val (6*n)) Q)
    (v : 0 < n) (u τ : ℝ) :
    secondAt x₀.val n a (influenceTest x₀ b u τ * Q) =
      -((τ:ℂ) • (onsite Λ (x₀,b)*Q)) := by
  have w := macro_window v x₀.val
  rw [secondAt,turn_mul,central_spin w q,spin_center w _ rfl,e.first,map_smul,
    one_smul,mul_zero,add_zero,turn_mul,central_spin w q,mul_zero,add_zero]
  change (_ ◃ₘ ((τ:ℂ) • z • onsite Λ (x₀,c))) * Q = _
  rw [turn_smulR,turn_smulR,turn_single,w.inside _ (near_self _ _),e.cycle.cycle.flip.first,
    map_smul,one_smul,smul_smul z,mul_neg,e.sq,neg_smul,one_smul,smul_neg,
    Matrix.neg_mul,Matrix.smul_mul]
  rfl

theorem response_center (c : Central (ball x₀.val (6*n)) Q) (v : 0 < n)
    (ρ : State (Bits Λ)) (a : Axis) (b τ : ℝ) :
    responseSum ρ x₀.val n (influenceTest x₀ a b τ * Q) =
      2*τ*(ρ.mean (onsite Λ (x₀,a)*Q)).re := by
  unfold responseSum
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> decide) with rfl | rfl | rfl
  case' inl => rw [second_center c v,standard.flip.second_center c v,
      standard.cycle.cycle.second_center c v]
  case' inr.inl => rw [second_center c v,standard.second_center c v,standard.cycle.flip.second_center c v]
  case' inr.inr => rw [second_center c v,standard.cycle.second_center c v,
      standard.cycle.cycle.flip.second_center c v]
  all_goals
    simp only [State.mean_zero,Complex.zero_re,State.mean_neg,State.mean_smul,
      Complex.neg_re,Complex.re_ofReal_mul]
    ring

end Magnets.Ward
