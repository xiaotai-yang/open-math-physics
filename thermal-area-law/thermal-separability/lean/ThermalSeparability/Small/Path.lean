import ThermalSeparability.Small.Testing
import ThermalSeparability.Analysis.Small

/-! A test on a small reference can be evaluated on a single strip.
The physical side need only be Hermitian. At the other edge the
full transpose is bounded by one. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X]
  [DecidableEq Y] [DecidableEq E] {ε δ : ℝ}

open Analysis
variable {V : Matrix X Y ℂ} {W : Op C → ℂ → Matrix X Y ℂ}
  {D : Matrix (A × B) X ℂ} {M : Op (A × C)} {T L ξ : ℝ}


structure Path (V : Matrix X Y ℂ) (W : Op C → ℂ → Matrix X Y ℂ) (T ξ : ℝ) : Prop where
  norm : matHsNorm V = 1
  diff : ∀ Q, Entire (W Q)
  bound : ∀ Q, ‖Q‖ ≤ 1 → ∀ z, 0 ≤ z.re → z.re ≤ 1/2 → matHsNorm (W Q z) ≤ 1
  physical : ∀ t, |t| ≤ T → ∃ j : Op C →⋆ₐ[ℂ] Op Y, ∀ Q, ‖Q‖ ≤ 1 →
    matHsNorm (W Q (axis t)-V*(j Q)ᵀ) ≤ ξ*|t|
  mirror : ∀ t, |t| ≤ T → ∃ j : Op C →⋆ₐ[ℂ] Op Y, ∀ Q, ‖Q‖ ≤ 1 →
    matHsNorm (W Q (edge t)-V*j Q) ≤ ξ*|t|

def score (D : Matrix (A × B) X ℂ) (V : Matrix X Y ℂ) (W : Op C → ℂ → Matrix X Y ℂ)
    (M : Op (A × C)) (z : ℂ) := test D V (fun i j => W (cell M j i) z)

variable (s : Path V W T ξ)

include s in
omit [DecidableEq A] [DecidableEq B] [DecidableEq X] in
theorem score_diff (D : Matrix (A × B) X ℂ) (M : Op (A × C)) :
    Differentiable ℂ (score D V W M) := by
  apply Differentiable.fun_sum
  intro i _
  apply Differentiable.fun_sum
  intro j _
  exact ((Entire.const _).mul ((Entire.const _).mul (s.diff (cell M j i)))).trace

include s in
theorem score_bound [Nonempty C] (hd : ‖D‖ ≤ 1) (h : ‖M‖ ≤ 1) {z : ℂ}
    (a : 0 ≤ z.re) (b : z.re ≤ 1/2) :
    ‖score D V W M z‖ ≤ (Fintype.card A : ℝ)^2 :=
  (test_bound hd s.norm (fun i j => s.bound _ ((cell_le M j i).trans h) z a b)).trans_eq (mul_one _)

omit [DecidableEq A] in
theorem real_pair {N Z : Op A} (n : N.IsHermitian) (z : Z.IsHermitian) :
    (trace (N*Z)).im = 0 := by
  have e := trace_conjTranspose (N*Z)
  rw [conjTranspose_mul,n.eq,z.eq,trace_mul_comm,Complex.star_def] at e
  exact Complex.conj_eq_iff_im.mp e.symm

include s in
theorem score_axis [Nonempty C] (hd : ‖D‖ ≤ 1) (h : HermTest M) {t : ℝ} (ht : |t| ≤ T) :
    |(score D V W M (axis t)).im| ≤ (Fintype.card A:ℝ)^2*(ξ*|t|) := by
  obtain ⟨j,hj⟩ := s.physical t ht
  let N := amplify A j (pt M)
  have n : N.IsHermitian := embed_hermitian _ (pt_herm h.1)
  have z : (output D V).IsHermitian := (posSemidef_mul_conjTranspose_self _).1
  have k := test_change (W:=fun i l => W (cell M l i) (axis t)) hd s.norm N
    (fun i l => hj _ ((cell_le M l i).trans h.2))
  have a := (Complex.abs_im_le_norm _).trans k
  rw [Complex.sub_im,real_pair n z,sub_zero] at a
  exact a

include s in
theorem score_edge [Nonempty A] [Nonempty Y] [Nonempty C] (hd : ‖D‖ ≤ 1)
    (h : HermTest M) {t : ℝ} (ht : |t| ≤ T) :
    ‖score D V W M (edge t)‖ ≤ (output D V).trace.re + (Fintype.card A:ℝ)^2*(ξ*|t|) := by
  obtain ⟨j,hj⟩ := s.mirror t ht
  let N := (amplify A j M)ᵀ
  have n : ‖N‖ ≤ 1 := (op_transpose _).trans_le ((embed_norm _ _).trans h.2)
  have z : (output D V).PosSemidef := posSemidef_mul_conjTranspose_self _
  have k := test_change (W:=fun i l => W (cell M l i) (edge t)) hd s.norm N
    (fun i l => hj _ ((cell_le M l i).trans h.2))
  have a : ‖trace (N * output D V)‖ ≤ (output D V).trace.re :=
    (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
      ((mul_le_of_le_one_left (trNorm_nonneg _) n).trans_eq (trNorm_of_posSemidef z))
  exact (norm_le_norm_sub_add _ (trace (N * output D V))).trans
    ((add_le_add k a).trans_eq (add_comm _ _))



theorem time_cost {a : ℝ} (ht : 1 ≤ T) (h : a*ξ ≤ exp (-2*T)) :
    a*ξ ≤ exp (-T) ∧ ∀ t, |t| ≤ T → a*(ξ*|t|) ≤ exp (-T) := by
  refine ⟨h.trans (exp_le_exp.mpr (by linarith)),?_⟩
  intro t k
  rw [←mul_assoc]
  apply (mul_le_mul h (k.trans (by linarith [add_one_le_exp T] : T ≤ exp T))
    (abs_nonneg _) (exp_pos _).le).trans_eq
  rw [←exp_add]
  congr 1;ring

theorem estimate [Nonempty A] [Nonempty C] [Nonempty E] {σ : State (C × E)}
    {V : Matrix X (C × E) ℂ} {W : Op C → ℂ → Matrix X (C × E) ℂ}
    (s : Path V W T ξ) (h : Vᴴ*V = σ.matᵀ)
    (hz : ∀ Q, W Q 0 = V*(fstOp C E Q)ᵀ)
    (ht : 1 ≤ T) (hL : 0 ≤ L) (hg : Analysis.guard T L ≤ 1)
    (hd : (Fintype.card A:ℝ)^2 ≤ exp L) (hk : (Fintype.card A:ℝ)^2*ξ ≤ exp (-2*T)) :
    Estimate A σ (surcharge T L) := by
  intro M hm Z hZ hmarg
  obtain ⟨D,hD,k⟩ := compress σ h hZ hmarg
  have z : 0 ≤ Z.trace.re := (Complex.nonneg_iff.mp hZ.trace_nonneg).1
  have z' : Z.trace.re ≤ 1 := by
    have a := trace_mono_re hmarg
    rwa [trace_matPtrace1,State.trace_mat,Complex.one_re] at a
  have b : Uniform (score D V W M) :=
    ⟨_,by positivity,fun _ a b => score_bound s hD hm.2 a b⟩
  have e : score D V W M 0 = trace (pt (extend A C E M) * Z) := by
    rw [score,←k]
    simp_rw [hz]
    exact test_eq D V (pt (extend A C E M))
  change (trace (_ * Z)).re ≤ _
  rw [←e]
  refine small_test (score_diff s D M) b ht hL hg z z'
    (fun t => (score_bound s hD hm.2 (by simp) (by simp)).trans hd)
    (fun t => (score_bound s hD hm.2 (by simp) (by simp)).trans hd) ?_ ?_
  · intro t a
    apply (score_axis s hD hm a).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (time_cost ht hk).1 (abs_nonneg t)
  · intro t a
    apply (score_edge s hD hm a).trans
    exact add_le_add (congrArg (fun M => M.trace.re) (show output D V = Z from k)).le
      ((time_cost ht hk).2 _ a)

end ThermalSeparability.Small
