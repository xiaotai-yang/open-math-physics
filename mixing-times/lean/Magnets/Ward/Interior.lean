import Magnets.Ward.Cross

/-!
# A local test for the remainder of a mixed second derivative

For two packets of widths s ≤ t, K will be proportional to s/t.
Only a sum of two crossed terms needs a norm estimate.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C P Q U V : Op ι} {z w : ℂ}
variable {M δ u K : ℝ} {F G H J : Source ι} {m : Test ι}


structure Linked (U V : Op ι) (G H : Source ι) (K : ℝ) : Prop where
  outer : ‖H.1 ◃ₘ V ◃ₘ U ◃ₘ G.2‖ ≤ K^2
  inner : ‖G.1 ◃ₘ V ◃ₘ U ◃ₘ H.2‖ ≤ K^2
  both : ‖V ◃ₘ U ◃ₘ G.1 ◃ₘ H.2‖ ≤ K^2
  left : ‖U ◃ₘ G.2‖ ≤ K
  right : ‖V ◃ₘ H.2‖ ≤ K

structure Mild (F J G H : Source ι) (K : ℝ) : Prop where
  physical : Linked F.1 J.1 G H K
  current : Linked F.2 J.2 G H K
  symmetric : ‖F.1 ◃ₘ H.2 + (J.1 ◃ₘ G.2)ᴴ‖ ≤ K
  short : ‖F.2 ◃ₘ H.2‖ ≤ K
  flat : ‖J.2 ◃ₘ G.2‖ ≤ K

omit [DecidableEq ι] in
lemma distribute (U V : Op ι) (G H : Source ι) :
    V ◃ₘ U ◃ₘ score G H - ((U ◃ₘ H.2) ◇ₘ (V ◃ₘ G.2)) =
    (H.2 ◇ₘ (V ◃ₘ U ◃ₘ G.2)) + (G.2 ◇ₘ (V ◃ₘ U ◃ₘ H.2)) +
      ((U ◃ₘ G.2) ◇ₘ (V ◃ₘ H.2)) - V ◃ₘ U ◃ₘ G.1 ◃ₘ H.2 := by
  simp only [score,turn_subR,turn_joint,turn_addR]
  rw [swap (V ◃ₘ U ◃ₘ G.2),swap (V ◃ₘ G.2)]
  module

lemma Linked.control (l : Linked U V G H K)
    (q : Controlled m u δ) (i : 0 ≤ u) (j : 0 ≤ δ)
    (a : IBP m δ G) (b : IBP m δ H) (g : Size M G) (h : Size M H)
    (y : ‖U‖ ≤ M) (z : ‖V‖ ≤ M) :
    ‖m (V ◃ₘ U ◃ₘ score G H) - m ((U ◃ₘ H.2) ◇ₘ (V ◃ₘ G.2))‖ ≤
      2*δ*M^3 + 4*u*K^2 := by
  rw [←map_sub,distribute,map_sub,map_add,map_add]
  have r := b.short q i j (nested_budget z y g.2) l.outer
  have s := a.short q i j (nested_budget z y h.2) l.inner
  have p := q.bound i (joint_budget l.left l.right)
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add r s)) p)) (q.bound i l.both)).trans_eq (by ring))

lemma Mild.control (l : Mild F J G H K)
    (q : Controlled m u δ) (w : RealTest m) (i : 0 ≤ u) (j : 0 ≤ δ)
    (a : IBP m δ G) (b : IBP m δ H) (g : Size M G) (h : Size M H)
    (y : Size M F) (z : Size M J) (n : 1 ≤ M) :
    (m (action F J (score G H))).re ≤ 5*δ*M^4 + 10*u*K^2 := by
  have p := real_budget _
    |>.trans (l.physical.control q i j a b g h y.1 z.1)
  have r := (neg_le_neg (l.current.control q i j a b g h y.2 z.2)).trans (real_debt _)
  have k := cross q w i j (turn_budget y.1 h.2) (turn_budget z.1 g.2) l.symmetric
  have t := q.lower i (joint_budget l.short l.flat)
  rw [action,map_sub,Complex.sub_re]
  rw [Complex.sub_re] at p r
  linarith only [p,r,k,t,mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ n (by decide : 3 ≤ 4)) j]

end Magnets.Ward
