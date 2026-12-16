import Gibbs.Insertion.StripData

/-! # Contraction toward the two endpoint bounds -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {G : Energy (Bits Λ)} {ρ β : ℝ}



lemma Holds.slope (o : Holds F H n M β K)
    (g : Control H n R J ε ρ) (v : Adequate d n R J ε ρ M β)
    (i : X ⊆ Λ) (h : Supported X A) :
    Slope (fun t => F (run H (t:ℂ) A)) M β (K*‖A‖) (size Λ X (n^4)) := by
  intro x j
  refine ⟨_,(F.hasFDerivAt.comp_hasDerivAt (x:ℂ) (run_deriv H A x)).comp_ofReal,?_⟩
  have y := g.instant (o.2 x j) o.1 (zero_le_one.trans
    (height_one v.pos v.gain (rim_range j).1)) (v.top _ j) i h
  rw [mul_right_comm K] at y
  have p := o.1
  exact y.trans (mul_le_mul_of_nonneg_left (rate_by_size g v i) (by positivity))

lemma Holds.improve (o : Holds F H n M β K)
    (g : Control H n R J ε ρ) (v : Adequate d n R J ε ρ M β)
    (y : 0 ≤ a) (l : Bound F (n^4) a 1)
    (u : Bound (F.comp (run H (1/2))) (n^4) a 1) :
    Holds F H n M β (max (4*a) (ratioMax β ρ*K)) := by
  have t := o.1
  refine ⟨le_trans (by positivity) (le_max_left _ _),?_⟩
  intro x j X i A h
  have p (z : ℂ) := F.hasFDerivAt.comp_hasDerivAt z (run_deriv H A z)
  have e := l X i A h
  have f := u X i A h
  rw [one_mul,mul_right_comm a] at e f
  have k := Insertion.improve (f := fun z => F (run H z A))
    v.pos v.gain g.short.pos g.short.small (by positivity) (size_one _ _ _)
    (show 0 ≤ a*‖A‖ by positivity) (fun z => (p z).differentiableAt)
    (shifted_real o g v i h) (o.slope g v i h) (by simpa only [run_zero] using e) f j
  rw [ContinuousLinearMap.comp_apply,mul_right_comm _ _ ‖A‖,max_mul_of_nonneg _ _
    (norm_nonneg A),mul_assoc (4:ℝ),mul_assoc (ratioMax β ρ)]
  exact k

end Gibbs.Insertion

