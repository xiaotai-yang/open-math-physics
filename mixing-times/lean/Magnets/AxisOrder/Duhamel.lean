import Magnets.AxisOrder.TwoBases

/-! # A scalar comparison for a noncommuting exponential -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Magnets.AxisOrder
variable {μ ι : Type} [Fintype μ] [DecidableEq μ]
  {A B H P X Y : Op μ} {r t a b K g q : ℝ}

variable {F : Frame μ} {G T U : Op μ} {n D : ℕ} {s : ℝ}

omit [DecidableEq μ] in
lemma tr_right (A B C : Op μ) : tr (A*B*C) = tr (C*A*B) :=
  congrArg Complex.re (trace_mul_cycle _ _ _)

omit [DecidableEq μ] in
lemma tr_difference (c : Commute P G) (h : H = G+T) (X B Y : Op μ) :
    trace (P*(H*X)*B*Y + P*X*B*((-1:ℂ) • (Y*G))) =
      trace (P*T*X*(B*Y)) := by
  rw [neg_one_smul,Matrix.mul_neg,trace_add,trace_neg,←Matrix.mul_assoc (P*X*B),trace_mul_comm _ G,
    ←Matrix.mul_assoc G,←Matrix.mul_assoc G,←Matrix.mul_assoc G,←c.eq,h]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,trace_add]
  abel

lemma passage (c : Commute P G) (h : H = G+T) (B : Op μ) (t s : ℝ) :
    HasDerivAt (fun r => tr (P * heat H r * B * heat G (t-r)))
      (tr (P * T * heat H s * (B * heat G (t-s)))) s := by
  let φ := (traceLinearMap μ ℂ ℂ).toContinuousLinearMap
  let z := (s:ℂ)
  have e := (hasDerivAt_exp_smul_const' H z).const_mul P
  have f := (hasDerivAt_exp_smul_const G ((t:ℂ)-z)).scomp z ((hasDerivAt_id' z).const_sub (t:ℂ))
  have u := φ.hasFDerivAt.comp_hasDerivAt z ((e.mul_const B).mul f)
  simp only [Function.comp_def,Pi.mul_apply] at u
  have v := u.real_of_complex (z:=s)
  change HasDerivAt (fun r : ℝ => (trace (P * NormedSpace.exp ((r:ℂ) • H) * B *
      NormedSpace.exp (((t:ℂ)-r) • G))).re)
    (trace (P*(H*heat H s)*B*NormedSpace.exp (((t:ℂ)-s) • G) +
      P*heat H s*B*((-1:ℂ) • (NormedSpace.exp (((t:ℂ)-s) • G)*G)))).re s at v
  rw [tr_difference c h] at v
  simpa only [tr,heat,Complex.ofReal_sub] using v

lemma positive_change {f f' : ℝ → ℝ} (p : 0 ≤ t) (u : ∀ s, HasDerivAt f (f' s) s)
    (v : ∀ s ∈ Set.Icc 0 t, 0 ≤ f' s) (b : 0 ≤ f 0) : 0 ≤ f t := by
  have k := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    (fun x _ => (u x).continuousAt.continuousWithinAt)
    (fun x _ => (u x).hasDerivWithinAt) (fun x i => v x (interior_subset i))
  exact b.trans (k (Set.left_mem_Icc.mpr p) (Set.right_mem_Icc.mpr p) p)

end Magnets.AxisOrder
