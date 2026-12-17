import Magnets.Ward.Cost

/-!
# Estimates for averaged scores on one and two spatial scales

The mixed bound is one-sided. The single-score identity controls both signs.
-/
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

theorem Band.two (E : Expansion X r K) (p : ProfileAt h n K) (e : Frame a b c 1)
    (l : r ≤ s) (b₁ : s ≤ t) (k : Allow Λ K M n)
    (w : W.valid X m δ M) (q : V.valid X m δ M)
    (d : Controlled m u δ) (o : RealTest m) (v : 0 ≤ δ) (i : 0 ≤ u) :
    (m (W.combine X a b ◇ₘ (V.combine X a b)ᴴ)).re ≤
      (m (leading X h a b c)).re + mixedCost K u δ M n t s := by
  have y := d.upper i (V.mixed_sum E p l e)
  rw [map_sub,Complex.sub_re] at y
  have t₁ := V.total_cost p.large i v k.width k.big W.positive
  refine le_trans ?_ (show (m (∑ i ∈ V.all, (V.weight:ℂ) •
      mixed X a b c (star (V.field i)) h)).re +
      V.all.card*(V.weight*(23*δ*M^5+pairedError (K:=K) (n:=n) (t:=t) u s)) ≤
        (m (leading X h a b c)).re + mixedCost K u δ M n t s by linarith only [y,t₁])
  nth_rw 2 [combine]
  simp only [conjTranspose_sum,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    E.current.Z_star,joint_sumR,joint_smulR,map_sum,map_smul,smul_eq_mul,Complex.re_sum,mul_re]
  rw [←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  refine sum_le_sum fun j m' => ?_
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ V.nonneg
  rw [←add_assoc]
  exact W.fine_sum E p e l b₁ k (V.packet j m').starred w
    ⟨(q j m').reverse,by rw [star_star];exact (q j m').direct⟩ d o v i

lemma Band.combine_norm (k : Allow Λ K M n) (p : 1 ≤ K)
    (w : W.valid X m δ M) (a b : Axis) :
    ‖W.combine X a b‖ ≤ 2*M^3 := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => W.weight*(2*M^2)) ?_).trans ?_)
  · intro i j
    rw [norm_smul,Complex.norm_real,norm_of_nonneg W.nonneg]
    exact mul_le_mul_of_nonneg_left (((w i j).direct a).2.score ((w i j).reverse b).2) W.nonneg
  rw [sum_const,nsmul_eq_mul,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (W.count p k.width)
    (by positivity : 0 ≤ 2*M^2)).trans_eq (by ring)

def firstCost (K u δ M : ℝ) (n t : ℕ) :=
  2*δ*M^3 + u*bandFactor K*loss n t 1

theorem Band.one (E : Expansion X r K) (p : ProfileAt h n K) (e : Frame a b c 1)
    (l : r ≤ t) (k : Allow Λ K M n) (w : W.valid X m δ M)
    (d : Controlled m u δ) (v : 0 ≤ δ) (i : 0 ≤ u) (z₀ : ‖X c h‖ ≤ M) :
    ‖m (W.combine X a b ◇ₘ X c h) - m (Complex.I • tension X h a b c)‖ ≤
      firstCost K u δ M n t := by
  have r₁ := d.bound i (W.response E p l e)
  rw [one_smul,map_sub] at r₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ (m (W.applyTo X a b (X c h))) _).trans
    ((add_le_add (b:=2*δ*M^3) ?_ r₁).trans_eq (by unfold firstCost; ring))
  simp only [combine,applyTo,joint_sumL,joint_smulL,map_sum,map_smul,←sum_sub_distrib,
    ←smul_sub]
  have n₀ := k.big
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => W.weight*(2*δ*M*M)) ?_).trans ?_)
  · intro j m
    rw [norm_smul,Complex.norm_real,norm_of_nonneg W.nonneg]
    exact mul_le_mul_of_nonneg_left (((w j m).wick v a b _).trans
      (mul_le_mul_of_nonneg_left z₀ (by positivity))) W.nonneg
  rw [sum_const,nsmul_eq_mul,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (W.count p.large k.width)
    (by positivity : 0 ≤ 2*δ*M*M)).trans_eq (by ring)

end Magnets.Ward
