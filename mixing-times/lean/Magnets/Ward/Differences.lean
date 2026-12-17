import Magnets.Ward.Vary

/-! # Uniform cancellation through three rotations -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}

set_option maxHeartbeats 45000

lemma Term.pay (e : Term Λ) (v : 0 ≤ u) (q : n ≤ 8)
    (m : M = cost e.sites ^ n * e.size * u) : M ≤ e.fee * u := by
  rw [m,fee]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (cost_one _) q) e.nonneg) v

lemma Term.one_bound (e : Term Λ) (d : Axis)
    (b₀ : spin Λ a 1 ◃ₘ e.val d = 0)
    (p : Level e.sites f α ε)
    (t₀ : Lipschitz u k) (t₁ : 0 ≤ u) :
    ‖spin Λ a f ◃ₘ e.part d k‖ ≤ e.fee * (1*ε*α*u) := by
  have init := e.begin d t₀ t₁ ε
  have b1 := init.step p e.near e.fits.1 a
  refine (b1.cancel ?_).trans ?_
  · simp only [Term.part,turn_smulR,b₀,smul_zero]
  have i0 := p.1
  have z := p.2.1
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  try simp only [one_mul]
  exact e.pay (n := 3) (u := ε*α*u) (by positivity) (by decide) (by ring)

lemma Term.two_bound (e : Term Λ) (d : Axis)
    (b₀ : spin Λ a 1 ◃ₘ spin Λ b 1 ◃ₘ e.val d = 0)
    (p : Level e.sites f α ε) (q : Level e.sites g β ε)
    (t₀ : Lipschitz u k) (t₁ : 0 ≤ u) :
    ‖spin Λ a f ◃ₘ spin Λ b g ◃ₘ e.part d k‖ ≤ e.fee * (2*ε*α*β*u) := by
  have init := e.begin d t₀ t₁ ε
  have b1 := init.step q e.near e.fits.1 b
  have b2 := b1.step p e.near e.fits.1 a
  refine (b2.cancel ?_).trans ?_
  · simp only [Term.part,turn_smulR,b₀,smul_zero]
  have i0 := p.1
  have i1 := q.1
  have z := p.2.1
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  exact e.pay (n := 4) (u := (2:ℝ)*ε*α*β*u) (by positivity) (by decide) (by ring)

lemma Term.three_bound (e : Term Λ) (d : Axis)
    (b₀ : spin Λ a 1 ◃ₘ spin Λ b 1 ◃ₘ spin Λ c 1 ◃ₘ e.val d = 0)
    (p : Level e.sites f α ε) (q : Level e.sites g β ε) (r₁ : Level e.sites h γ ε)
    (t₀ : Lipschitz u k) (t₁ : 0 ≤ u) :
    ‖spin Λ a f ◃ₘ spin Λ b g ◃ₘ spin Λ c h ◃ₘ e.part d k‖ ≤ e.fee * (3*ε*α*β*γ*u) := by
  have init := e.begin d t₀ t₁ ε
  have b1 := init.step r₁ e.near e.fits.1 c
  have b2 := b1.step q e.near e.fits.1 b
  have b3 := b2.step p e.near e.fits.1 a
  refine (b3.cancel ?_).trans ?_
  · simp only [Term.part,turn_smulR,b₀,smul_zero]
  have i0 := p.1
  have i1 := q.1
  have i2 := r₁.1
  have z := p.2.1
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  exact e.pay (n := 5) (u := (3:ℝ)*ε*α*β*γ*u) (by positivity) (by decide) (by ring)


lemma Term.joint_bound (e : Term Λ) (w : Frame a b c z) (p : Level e.sites f α ε)
    (t₀ : Lipschitz u k) (t₁ : 0 ≤ u) :
    ‖spin Λ a f ◃ₘ e.part b k + spin Λ b f ◃ₘ e.part a k‖ ≤ e.fee * (2*ε*α*u) := by
  have m (a b : Axis) := (e.begin b t₀ t₁ ε).step p e.near e.fits.1 a
  have h : (f e.left • (spin Λ a 1 ◃ₘ e.part b k)) +
      (f e.left • (spin Λ b 1 ◃ₘ e.part a k)) = 0 := by
    rw [Term.part,Term.part,turn_smulR,turn_smulR,e.vector.other w,e.vector.other w.flip,
      neg_smul,smul_neg,smul_neg,add_neg_cancel]
  have q := (m a b).delta
  have r₁ := (m b a).delta
  have i := p.1
  have j := p.2.1
  have t := (norm_add_le _ _).trans (add_le_add q r₁)
  rw [sub_add_sub_comm,h,sub_zero] at t
  refine t.trans (e.pay (n:=3) (by positivity) (by decide) ?_)
  push_cast
  ring

end Magnets.Ward
