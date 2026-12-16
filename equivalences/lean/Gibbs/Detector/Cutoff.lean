import Gibbs.Detector.Consequences

/-! # The low spectral projection and its complement detect opposite states -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Detector
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op ι →⋆ₐ[ℂ] Op μ}
  {a b c x y δ ε : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}

lemma left_cut (q : Projection P)
    (h : 1-P = B*A) (l : 1-P = A*B) :
    P*A*P = P*A := by
  have x : (1-P)*A = A*(1-P) := by
    calc
      _ = A*B*A := by rw [←l]
      _ = _ := by rw [Matrix.mul_assoc,←h]
  rw [Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one] at x
  have o : P*A = A*P := by simpa using congrArg (fun W => (A-W)) x
  rw [Matrix.mul_assoc,←o,←Matrix.mul_assoc,q.sq]

lemma cutoff (f : Op ι →⋆ₐ[ℂ] Op μ) {D : Op ι} (h : D.IsHermitian) (p : 0 < a) :
    ∃ Q : Op ι, Projection Q ∧ ‖f Q * f D‖ ≤ a ∧
      ∀ σ : State μ, amp σ (1 - f Q) ≤ a⁻¹ * amp σ (f D) := by
  obtain ⟨P,B,q,e,y,k,l⟩ := LocalTest.spectral h p
  rw [left_cut q k l] at e
  refine ⟨P,q,?_,?_⟩
  · rw [←map_mul]
    exact (embed_norm f _).trans e
  intro σ
  rw [←map_one f,←map_sub,k,map_mul]
  exact (amp_mul σ _ _).trans (mul_le_mul_of_nonneg_right
    ((embed_norm f _).trans y) (nn _ _))

end Gibbs.Detector
