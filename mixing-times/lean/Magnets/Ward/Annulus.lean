import Magnets.Ward.Stack

/-!
# The annular inequality

For positive tests it bounds the total signed curvature. The estimate is
stable under a small additive defect in positivity and in the three
integration by parts identities.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {N i j : ℕ}


def gainFactor (K : ℝ) := 3*(multFactor K + crossFactor K + 4*bandFactor K)

lemma gain_pos (p : 1 ≤ K) : 0 < gainFactor K := by
  have i := crossFactor_pos p
  have j := factor_pos p
  unfold gainFactor multFactor
  positivity

def defect (X : Stream Λ) (h : Profile) (a : Axis) :=
  responseTerm X a h - (X a h ◇ₘ X a h)

variable (D : Stack X h m r N K u δ M)

include D in
lemma Stack.axis (e : Frame a b c 1) :
    -((m (leading X h a b c)).re + (23*δ*M^6 + u*multFactor K/N) +
      2*((m (tension X h a b c)).re + (2*δ*M^3 + 2*u*bandFactor K/N)) +
        u*crossFactor K/N + 9*δ*M^6) ≤ (m (X c h ◇ₘ X c h)).re := by
  have y := D.expansion.current.real c h
  rw [D.profile.real] at y
  exact square (D.entry a b) D.bound D.small D.real D.positive D.allow.big y
    (D.large c) (fun _ v => D.entry_norm _ _ v)
    (fun _ p _ q => D.double e p q) (fun _ v => D.once e v)

include D in
theorem Stack.annular :
    (m (defect X h 0)).re + (m (defect X h 1)).re + (m (defect X h 2)).re ≤
      gainFactor K * u / N + 108*δ*M^6 := by
  have h₀ := D.axis standard
  have h₁ := D.axis standard.cycle
  have h₂ := D.axis standard.cycle.cycle
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.allow.big
    (by decide : 3 ≤ 6)) D.small
  simp only [leading,tension,value,defect,responseTerm,map_sub,Complex.sub_re,
    div_eq_mul_inv,gainFactor] at h₀ h₁ h₂ ⊢
  linarith only [h₀,h₁,h₂,y]

end Magnets.Ward
