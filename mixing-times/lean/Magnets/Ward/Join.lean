import Magnets.Ward.Store

/-! # Summing the overlap cost of two bands -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}

variable (W : Band h n t K) (V : Band h n s K)

structure Allow (Λ : Region 2) (K M : ℝ) (n : ℕ) : Prop where
  big : 1 ≤ M
  size : K ≤ M
  width : K*n ≤ M
  area : Λ.card*(2*K) ≤ M

lemma Band.count (j : 1 ≤ K) (q : K*n ≤ M) : W.all.card * W.weight ≤ M :=
  W.mass.trans ((mul_le_of_le_one_right (by positivity) (invs_le W.positive)).trans q)

lemma mul_re (v : ℝ) (z : ℂ) : ((v:ℂ)*z).re = v*z.re := by simp

def pairedError (u : ℝ) (s : ℕ) :=
  10*u*(rate K (2*K*s*invs t) K)^2*(K*t*invs n) +
    u*(3*(localFactor K K*s*tolerance K n t (3*s)))

lemma Band.fine_sum (E : Expansion X r K) (j : ProfileAt h n K)
    (e : Frame a b c 1) (l : r ≤ s) (b₁ : s ≤ t)
    (k : Allow Λ K M n) (p : Packet x s K g)
    (w : W.valid X m δ M) (q : Pairing X m δ M g)
    (d : Controlled m u δ) (o : RealTest m) (v : 0 ≤ δ) (i : 0 ≤ u) :
    (m (W.combine X a b ◇ₘ Z X a b g)).re ≤
      (m (mixed X a b c g h)).re + 23*δ*M^5 + pairedError (K:=K) (n:=n) (t:=t) u s := by
  have z := k.big
  have u₀ := j.large
  have k₁ := W.nonneg
  have n₀ := invs_pos W.large
  have h₀ := W.tol u₀ (3*s)
  have α : (m (W.gain X a b c g x)).re ≤ (m (mixed X a b c g h)).re +
      u*(3*(localFactor K K*s*tolerance K n t (3*s))) := by
    have l₁ := d.upper i (W.gain_bound E j l e p)
    rw [map_sub,Complex.sub_re] at l₁
    linarith only [l₁]
  have ψ := mul_le_mul_of_nonneg_right (W.count u₀ k.width)
    (show 0 ≤ 23*δ*M^4 by positivity)
  have σ := mul_le_mul_of_nonneg_left (W.overlap x)
    (show 0 ≤ 10*u*(rate K (2*K*s*invs t) K)^2 by positivity)
  let b' := 10*u*(rate K (2*K*s*invs t) K)^2
  have ζ : (m (W.combine X a b ◇ₘ Z X a b g)).re ≤
      (m (W.gain X a b c g x)).re + W.all.card*(W.weight*(23*δ*M^4)) +
        b'*(∑ i ∈ W.all, if W.center i ∈ ball x (4*t) then W.weight else 0) := by
    simp only [combine,gain,joint_sumL,joint_smulL,map_sum,map_smul,smul_eq_mul,
      Complex.re_sum,mul_re]
    rw [←nsmul_eq_mul,←sum_const,Finset.mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun t' m' => ?_
    have y := mul_le_mul_of_nonneg_left (two_radii E u₀ e (W.packet t' m') p l b₁
      (w t' m') q d o v i k.big k.size k.area) k₁
    refine y.trans_eq ?_
    unfold b'
    split <;> ring
  unfold pairedError
  unfold b' at ζ
  linarith only [ψ,σ,ζ,α]

end Magnets.Ward
