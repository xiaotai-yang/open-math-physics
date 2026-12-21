import JointAreaLaws.Rates.Four
import JointAreaLaws.Fold.Cycle

/-! An ordered product of the rounded four-layer matrices estimates the unnormalized numerator to the prescribed accuracy. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Port Channel Loop Numeric
namespace Plan
variable {m : ℕ} {J K A : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype A] [DecidableEq A] [Nonempty A] {a : Plan} {z y : ℂ}
    {E : Finset (Fin m) → Energy (Fin m → a.Physical A)}
    {B D : Fin m → Op (a.Register A × a.Register A)}
    {P : Fin m → a.Package A J} {Q : Fin m → a.Package A K}
    {V W R S : Fin m → Op (a.Physical A)}

theorem scalar_small (a : Plan) :
    2*a.margin*exp 9 + 15*a.error ≤ a.tolerance := by
  unfold margin error tolerance
  rw [mul_assoc,← exp_add]
  exact add_exp (mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) le_rfl
    (exp_pos _).le le_rfl) (mul_exp (bound_exp (by norm_num : (15:ℝ) ≤ 1+14)) le_rfl
    (exp_pos _).le le_rfl) (by linarith [a.prec_min]) (by linarith [a.prec_min])

theorem Certificate.numerator
    (h : a.Certificate (finRotate m) B P E z) (g : a.Certificate (finRotate m) D Q E y)
    (hm : 0 < m) (ha : Alphabet A a) (hz : z.re = 1/4) (hy : y.re = 1/4)
    (hu : Process.total a.weight E univ ≤ exp 1 * (E ∅).Z)
    (hv : ∀ i,‖V i‖ ≤ 1) (hw : ∀ i,‖W i‖ ≤ 1) (hr : ∀ i,‖R i‖ ≤ 1) (hs : ∀ i,‖S i‖ ≤ 1)
    (j : J) (k : K)
    (Z : Fin m → Numeric.Block (SideLabels J × SideLabels K))
    (hc : ∀ i,Engine.Pool.approx a.size
      (Loop.transfer (Port.gate
        (a.four (finRotate m) B P j D Q k V W R S).weights
        (a.four (finRotate m) B P j D Q k V W R S).terms i)) (Z i))
    {u : Option (Numeric.Block (SideLabels J × SideLabels K))}
    (ho : Fold.Ordered (4*a.size) (List.ofFn Z) u) :
    let A := u.getD (Fold.nilBlock _)
    A.Small (4*a.size) ∧
      ‖trace A.value - ((E ∅).Z:ℂ)*composed (finRotate m) (E ∅) z y V W R S‖ ≤
        a.tolerance*(E ∅).Z := by
  let T := a.four (finRotate m) B P j D Q k V W R S
  have ht : T.Limit (finRotate m) 1 (a.fault^4) (exp 9*(E ∅).Z) (a.stepCost^4) :=
    h.budget g hz hy hu hv hw hr hs j k
  have hl (i : Fin m) : Numeric.Leaf (4*a.size) (4*a.size) (Numeric.files T i (ht.weights i))
      (Z i) := by
    obtain ⟨F,hF,hM⟩ := hc i
    rw [hF] at hM ⊢
    have hp := Numeric.pivot (h.invert j) (g.invert k) V W R S a.inv_four i
    exact (Numeric.file_leaf ht i F ha.local_trace hp hM).leaf a.size_pos
  have hP := ho.from_table hl hm (Fold.nilBlock _)
  refine ⟨hP.small,?_⟩
  have hi := (h.labels.trace g.labels).growth (m := m) (by simpa using h.groups)
    (x := a.fault^4) (by
      rw [abs_of_nonneg (by have := a.fault_one;positivity)]
      exact power_exp a.fault_le (zero_le_one.trans a.fault_one) _ (by push_cast;linarith [a.log_min]))
  have hg := Numeric.file_error hm ht (one_le_pow₀ a.fault_one)
    (mul_nonneg (exp_pos _).le (E ∅).Z_pos.le) hP
    (by have := a.size_pos;omega) hi a.margin_small
  apply (norm_sub_le_norm_sub_add_norm_sub _ (trace (T.value (finRotate m))) _).trans
  apply (add_le_add hg (h.analytic g hz hy hu hv hw hr hs j k)).trans
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right a.scalar_small (E ∅).Z_pos.le

end Plan


end JointAreaLaws.Rates
