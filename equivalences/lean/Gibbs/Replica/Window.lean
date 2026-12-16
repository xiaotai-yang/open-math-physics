import Gibbs.Replica.Assembly

/-! # The two-layer window bound with arbitrary coupled ends -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Expansion
variable {d R r : ℕ} {Λ I Q : Region d} {H : Interaction d}
  {u : I ⊆ Λ} {z : Q ⊆ Λ} {S : Finset (Region d)} {J C : ℝ}
  {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {g₁ g₂ : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}
  {a₁ : Frame u g₁ (f.comp j)} {a₂ : Frame u g₂ (f.comp j)}
  {b₁ : Frame z g₁ f} {b₂ : Frame z g₂ f}
  [Nonempty ι] [Nonempty κ] [Nonempty μ] {D : Energy μ}

theorem window (p : Expansion Λ H S R) (q : Separate (p.toSpin a₁ b₁) (p.toSpin a₂ b₂))
    (h : I.Nonempty) (c : TailConstant d C) (y : 0 ≤ J) (t : Incident Λ H J)
    (k : hood Λ I (R+r+R) ⊆ Q) (e : (parallel q).Represents D.mat) :
    windowGap D.gibbs j f ≤
      2*pref d R J C * (1+sourceMass H I S) * exp (-rate d R J * r) := by
  let s := 2 * rate d R J * r
  let K := piecesPerTerm d R * J * C
  have hs : 0 ≤ s := mul_nonneg (mul_nonneg zero_le_two (rate_pos _ _ y).le) (by positivity)
  have hk : 0 ≤ K := mul_nonneg (mul_nonneg (pieces_pos _ _).le y) c.1.le
  have hg : 0 ≤ sourceMass H I S := source_nonneg
  have l := p.at_exit c y t k h u
  have exp_eq : -(1/2)*(r:ℝ) = -((velocity d R J+2)*s) := by
    have v := velocity_pos d R y
    unfold s rate
    field_simp
    ring
  rw [exp_eq] at l
  have v := speed q (p.speed a₁ b₁ h y t) (p.speed a₂ b₂ h y t)
  have w : ((parallel q).net ι).endCost (Sum.elim (p.weight h) (p.weight h)) ≤
      2*(K*(1+sourceMass H I S)) * exp (-((velocity d R J+2)*s)) := by
    rw [far,two_mul,add_mul]
    exact add_le_add l l
  have m := e.exponential (D := D) v hs (by positivity) w
  rw [start,show -(s/2) = -rate d R J * r by unfold s; ring] at m
  refine m.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  change 32 * (2 * (2*sourceMass H I S+2*sourceMass H I S) + 1 + 2*(K*(1+sourceMass H I S))) ≤
    2 * (32 * (4 + K)) * (1 + sourceMass H I S)
  linarith

end Gibbs.Replica
