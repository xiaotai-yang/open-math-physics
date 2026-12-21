import ThermalSeparability.Information.Cross
import ThermalSeparability.Analysis.Forecast

/-!
# Prediction of a transposed marginal

Replace the first vector in a scalar product by its recovered version.
Both occurrences of the error are the very same deficit, on different
vertical sides of the strip.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

theorem real_of_star {a : ℂ} (h : star a = a) : (a.re : ℂ) = a := by
  have e := congrArg Complex.im h
  simp at e
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im];linarith

theorem trace_real {A : Type} [Fintype A] {T : Op A} (h : T.IsHermitian) :
    (T.trace.re : ℂ) = T.trace :=
  real_of_star ((trace_conjTranspose T).symm.trans (congrArg trace h.eq))

theorem mean_real {A : Type} [Fintype A] [DecidableEq A] (ρ : State A)
    {T : Op A} (h : T.IsHermitian) :
    ((ρ.mean T).re : ℂ) = ρ.mean T :=
  real_of_star ((ρ.mean_star T).symm.trans (congrArg ρ.mean h.eq))

theorem estimate_pair {A : Type} [Fintype A] (X Y T : Op A) (h : matHsNorm T ≤ 1) :
    ‖trace (Xᴴ*T) - trace (Yᴴ*T)‖ ^ 2 ≤ matHsNorm (X-Y) ^2 := by
  rw [← trace_sub,← Matrix.sub_mul,← conjTranspose_sub]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_trace_mul_le_hsNorm _ _).trans ((mul_le_of_le_one_right
    (matHsNorm_nonneg _) h).trans_eq (matHsNorm_conjTranspose _))

namespace Predict

variable {R B Y : Type} [Fintype R] [Fintype B] [Fintype Y]
  [DecidableEq R] [DecidableEq B] [DecidableEq Y]
  {ρ : State ((R × B) × Y)} {M : Op (R × Y)}

def front (ρ : State ((R × B) × Y)) (z : ℂ) :=
  sndOp R B (cp (right (left ρ)) (-z)) * cp (left ρ) z

def upper (ρ : State ((R × B) × Y)) (z : ℂ) :=
  tailOp R B Y (cp (right (ungroup ρ)) z)

def column (ρ : State ((R × B) × Y)) (M : Op (R × Y)) (z : ℂ) :=
  upper ρ z * rims R B Y M * fstOp (R × B) Y (front ρ z)

theorem split (ρ : State ((R × B) × Y)) (z : ℂ) :
    recovered ρ z = upper ρ z * fstOp (R × B) Y (front ρ z) := by
  rw [recovered,rotatedInsert,map_mul,tail_middle,Matrix.mul_assoc,← map_mul];rfl

theorem front_path (h : ρ.Faithful) :
    PowerPath (left ρ) (front ρ) (- S (right (left ρ)) + S (left ρ)) :=
  (PowerPath.neg _ (faithful_right (faithful_left h)) (mean_snd _)).mul
    (PowerPath.pos (StarAlgHom.id ℂ _) (faithful_left h) (fun _ => rfl))

theorem upper_path (h : ρ.Faithful) :
    PowerPath ρ (upper ρ) (S (right (ungroup ρ))) :=
  PowerPath.pos _ (faithful_right (faithful_ungroup h)) (mean_tail ρ)

theorem lower_path (h : ρ.Faithful) :
    PowerPath ρ (fun z => fstOp (R × B) Y (front ρ z))
      (- S (right (left ρ)) + S (left ρ)) :=
  (front_path h).lift _ (mean_fst _)

theorem tested_zero (h : ρ.Faithful) (M : Op (R × Y)) :
    test ρ (column ρ M) 0 = (rimState ρ).mean M := by
  rw [test,sub_zero,cp_one,column,(upper_path h).start,one_mul,
    show (fstOp (R × B) Y) (front ρ 0) = 1 from (lower_path h).start,mul_one]
  exact rim_mean _ _

theorem tested_diff (h : ρ.Faithful) (M : Op (R × Y)) :
    Differentiable ℂ (test ρ (column ρ M)) := by
  intro z
  have d₀ := (cp_deriv h (1-z)).scomp z ((hasDerivAt_id' z).const_sub 1)
  have d₁ := ((upper_path h).diff z).hasDerivAt
  have d₂ := ((lower_path h).diff z).hasDerivAt
  exact (trace_deriv (d₀.fun_mul ((d₁.fun_mul
    (hasDerivAt_const z (rims R B Y M))).fun_mul d₂))).differentiableAt

theorem tested_bounded (h : ρ.Faithful) (hm : Admissible M) :
    Uniform (test ρ (column ρ M)) := by
  obtain ⟨C,hC,h1⟩ := (upper_path h).bound
  obtain ⟨D,hD,h2⟩ := (lower_path h).bound
  refine ⟨Fintype.card ((R × B) × Y) * (C*D),by positivity,fun z hl hr => ?_⟩
  have hc : 0 ≤ (1-z).re := by simp; linarith
  apply (trace_op _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) ((cp_ball _ hc).op hc)).trans
  apply (norm_mul_le _ _).trans
  refine mul_le_mul ?_ (h2 _ hl hr) (norm_nonneg _) hC
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((embed_norm _ _).trans hm.2.1)).trans (h1 _ hl hr))

theorem predict_left (h : ρ.Faithful) (hm : Admissible M) (t : ℝ) :
    ∃ x : ℝ, ‖test ρ (column ρ M) (axis t) - (x:ℂ)‖^2 ≤
      2*(1 - (test ρ (recovered ρ) (axis t)).re) := by
  let L := upper ρ (axis t)
  let V := fstOp (R × B) Y (front ρ (axis t))
  let P := rims R B Y M
  have hu : L ∈ unitaryGroup _ ℂ := (upper_path h).unit t
  have hv : V ∈ unitaryGroup _ ℂ := (lower_path h).unit t
  have hp : P.IsHermitian := embed_hermitian _ hm.1
  have ha : (Vᴴ*P*V).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,hp.eq,conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have h1 : matHsNorm (column ρ M (axis t) * ρ.eval sqrt) ≤ 1 := by
    change matHsNorm (L * P * V * _) ≤ _
    rw [Matrix.mul_assoc,Matrix.mul_assoc,matHsNorm_mul_unitary_left hu]
    apply (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
    rw [matHsNorm_mul_unitary_left hv,root_hs,mul_one]
    exact (embed_norm _ _).trans hm.2.1
  have he : trace ((recovered ρ (axis t) * ρ.eval sqrt)ᴴ * (column ρ M (axis t)*ρ.eval sqrt)) =
      ρ.mean (Vᴴ*P*V) := by
    rw [split]
    change trace ((L*V*ρ.eval sqrt)ᴴ * (L*P*V*ρ.eval sqrt)) = _
    rw [conjTranspose_mul,conjTranspose_mul,root_star]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Lᴴ L,unitaryGroup_conjTranspose_mul hu,mul_one,
      trace_mul_cycle]
    simp only [← Matrix.mul_assoc,root_sq,State.mean]
  refine ⟨(ρ.mean (Vᴴ*P*V)).re,?_⟩
  rw [mean_real ρ ha,← he,PowerPath.axis_pair,
    ← (recover_path h).axis_deficit h]
  exact estimate_pair _ _ _ h1

omit [DecidableEq R] [DecidableEq B] [DecidableEq Y] in
theorem cross_pair (P T : Op ((R × B) × Y)) :
    trace ((cross P)ᴴ * cross T) = trace (Pᴴ*T) := by
  rw [hs_inner_sum,hs_inner_sum]
  simpa only [Fintype.sum_prod_type] using
    (crossEquiv R B Y).sum_comp (fun ij => star (P ij.1 ij.2) * T ij.1 ij.2)

def predicted (ρ : State ((R × B) × Y)) (M : Op (R × Y)) (t : ℝ) :=
  trace ((recovered ρ (edge t))ᴴ * column ρ M (edge t))

theorem predicted_real (ρ : State ((R × B) × Y)) (hm : Admissible M) (t : ℝ) :
    ((predicted ρ M t).re:ℂ) = predicted ρ M t := by
  unfold predicted
  rw [← cross_pair,split,column,upper,cross_action]
  apply trace_real
  rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    (pt_preserves hm).1.eq,Matrix.mul_assoc]

theorem predict_right (h : ρ.Faithful) (hm : Admissible M) (t : ℝ) :
    ‖test ρ (column ρ M) (edge t) - ((predicted ρ M t).re : ℂ)‖^2 ≤
      2*(1 - (test ρ (recovered ρ) (edge t)).re) := by
  have ht := crossed_bound (cp (right (ungroup ρ)) (edge t)) (front ρ (edge t)) hm
  have hu : matHsNorm (column ρ M (edge t)) ≤ 1 := by
    apply ht.trans
    have e := recovered_hs h (edge_re t)
    rw [split] at e
    exact e.le
  rw [← edge_error h, predicted_real _ hm, test,cp_complement _ (edge_re _)]
  exact estimate_pair _ _ _ hu

theorem prediction (h : ρ.Faithful) (hm : Admissible M) :
    Predicts (test ρ (recovered ρ)) (test ρ (column ρ M)) (fun t => (predicted ρ M t).re) :=
  ⟨tested_diff h M, tested_bounded h hm, predict_left h hm,predict_right h hm⟩

end Predict
end ThermalSeparability
