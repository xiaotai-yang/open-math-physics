import Magnets.Ring.Insertion

/-! # Converting annular curvature to a second derivative at the central site -/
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
variable (G : Prepared D o n r X K M ε)

def secondAt (o : Site 2) (n : ℕ) (a : Axis) (P : Op (Bits Λ)) :=
  spin Λ a (macroSpin o n) ◃ₘ spin Λ a (macroSpin o n) ◃ₘ P

namespace Prepared
include G

lemma active (c : Central (cuff Λ o n) P) (h : Windowed o n 0 f)
    (m : ∀ a, spin Λ a f ◃ₘ P = 0) (v : ε*‖P‖ ≤ δ) :
    Active X (insertTest D.gibbs cuff_sub P) δ M f := by
  intro a
  have q := G.large
  refine ⟨ward_insert c (m a) (G.error h a) v,?_,G.norm h _⟩
  exact (spin_size a zero_le_one h.size).trans
    ((mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ 2*K) (Nat.cast_nonneg _)).trans
      G.allow.area)

lemma double (a : Axis) (c : Central (cuff Λ o n) P) (v : ε*‖P‖ ≤ δ) :
    -(D.gibbs.mean (secondAt o n a P)).re ≤
    (insertTest D.gibbs cuff_sub P (defect X (macroSpin o n) a)).re + 2*δ*M := by
  let h := macroSpin o n
  let F : Source (Bits Λ) := (spin Λ a h,localOp cuff_sub (X a h))
  have w := macro_window G.pos o
  have q : Size M F := ⟨G.charge w a,(localOp_norm _ _).trans (G.norm w a)⟩
  have b := ward_test (G.error w a)
  have g := b.twice b q q G.tiny P
  have k : score F F = localOp cuff_sub (-defect X h a) := by
    simp only [score,F,defect,responseTerm,map_sub,raise_spin,raise_joint,neg_sub]
  have l : action F F P = secondAt o n a P := by
    simp only [action,F,turn_comm (c.commutes cuff_sub (X a h)).symm,turn_zeroR,sub_zero]
    rfl
  change ‖D.gibbs.mean (score F F ◇ₘ P) - D.gibbs.mean (action F F P)‖ ≤ _ at g
  rw [k,l,joint_comm_eq (c.commutes cuff_sub _),← insert_eq,map_neg] at g
  have m := (real_budget _).trans g
  rw [Complex.sub_re,Complex.neg_re] at m
  have p := G.allow.big
  change _ ≤ (insertTest D.gibbs cuff_sub P (defect X h a)).re + _
  linarith only [m,mul_le_mul_of_nonneg_right v (by linarith : 0 ≤ M)]

end Prepared
end Magnets.Ward
