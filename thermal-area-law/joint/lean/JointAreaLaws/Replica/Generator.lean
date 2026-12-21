import JointAreaLaws.Replica.Closed
import JointAreaLaws.LowerSpectrum

/-! First derivatives of the replicated product. The endpoint energy need not have a bounded norm. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped ComplexOrder MatrixOrder
variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

def repeated (I : Type) [Fintype I] [DecidableEq I] (A : Op X) := ∑ i : I, oneFactor i A

theorem repeated_smul (a : ℂ) (M : Op X) :
    repeated I (a • M) = a • repeated I M := by
  simp only [repeated,single_map,map_smul,Finset.smul_sum]

theorem deriv_map (e : Op X →⋆ₐ[ℂ] Op Y) {F : ℝ → Op X} {M : Op X}
    (h : HasDerivAt F M 0) : HasDerivAt (fun t => e (F t)) (e M) 0 := by
  let L : Op X →ₗ[ℝ] Op Y :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun c M => by simp [← Complex.coe_smul] }
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt 0 h

theorem tensor_partial (s : Finset I) {F : ℝ → Op X} {M : Op X}
    (h0 : F 0 = 1) (h : HasDerivAt F M 0) :
    HasDerivAt (fun t => tensor (fun i => if i ∈ s then F t else 1))
      (∑ i ∈ s,oneFactor i M) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa [tensor_one] using hasDerivAt_const (0:ℝ) (1:Op (I → X))
  | insert i s hi ih =>
    let H (t : ℝ) := tensor (fun j => if j ∈ s then F t else (1:Op X))
    have hh : H 0 = 1 := by simp [H,h0,tensor_one]
    have hu : HasDerivAt (fun t => oneFactor i (F t)) (oneFactor i M) 0 := by
      simp only [single_map];exact deriv_map _ h
    have he (t) : tensor (fun j => if j ∈ insert i s then F t else (1:Op X)) =
        oneFactor i (F t) * H t := by
      unfold H;rw [oneFactor,tensor_mul]
      congr 1;funext j
      by_cases hj : j = i
      · subst j;simp [hi]
      simp [hj]
    have ht := hu.mul (show HasDerivAt H _ 0 from ih)
    have hl : oneFactor i (F 0) = 1 := by rw [single_map,h0,map_one]
    rw [hh,hl,one_mul,mul_one] at ht
    rw [sum_insert hi,show (fun t => tensor (fun j => if j ∈ insert i s then F t else (1:Op X))) =
        (fun t => oneFactor i (F t) * H t) from funext he]
    exact ht

theorem tensor_deriv (I : Type) [Fintype I] [DecidableEq I] {F : ℝ → Op X} {M : Op X}
    (h0 : F 0 = 1) (h : HasDerivAt F M 0) :
    HasDerivAt (fun t => tensor (fun _ : I => F t)) (repeated I M) 0 := by
  simpa only [mem_univ,if_true] using tensor_partial (univ : Finset I) h0 h

variable {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
  (H : Energy (X × Y)) (M : Op (Space X Y W))

def generator (σ : Perm I) :=
  repeated I (leftOp _ (Layer W) H.mat) + renameOp (twist X Y W σ.symm) (repeated I M)

theorem step_start (σ : Perm I) :
    ringStep (W := W) σ (1 : Op (X × Y)) 1 = 1 := by
  rw [ringStep,map_one,tensor_one,map_one,mul_one]

theorem step_deriv (σ : Perm I) (z : ℂ) (F : ℝ → Op (Space X Y W))
    (h0 : F 0 = 1) (h : HasDerivAt F ((-z) • M) 0) :
    HasDerivAt (fun t : ℝ => ringStep σ (heat H (t*z)) (F t)) ((-z) • generator H M σ) 0 := by
  have hk := deriv_map (leftOp _ (Layer W)) (heat_derivative H z)
  have ht := tensor_deriv I (F := fun t : ℝ => leftOp _ (Layer W) (heat H (t*z))) (by simp) hk
  have hu := deriv_map (renameOp (twist X Y W σ.symm)) (tensor_deriv I h0 h)
  simpa only [generator,ringStep,Complex.ofReal_zero,zero_mul,heat_zero,h0,map_one,
    tensor_one,one_mul,mul_one,map_smul,repeated_smul,smul_add] using ht.mul hu

variable [Nonempty X] [Nonempty Y] [∀ i,Nonempty (W i)] {b : ℝ}

theorem heat_short (h : 0 ≤ leftOp _ (Layer W) H.mat + M) (hc : ‖M‖ ≤ b)
    (z : ℂ) (hz : 0 ≤ z.re) : opNorm (heat H z) ≤ exp (‖z‖ * b) := by
  obtain ⟨i,hi⟩ := heat_op_at H z
  let m := Classical.arbitrary (Layer W)
  let G := H.pair (zeroEnergy (Layer W))
  have he : G.mat = leftOp _ (Layer W) H.mat := by
    rw [Energy.pair_mat,zeroEnergy_mat];simp; rfl
  have hh := energy_lower G M (by rwa [he]) (i,m)
  change -‖M‖ ≤ H.E i + 0 at hh
  apply hi.trans
  apply exp_le_exp.mpr
  nlinarith [Complex.re_le_norm z,norm_nonneg M]

theorem build (I : Type) [Fintype I] [DecidableEq I]
    (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b) (h : 0 ≤ leftOp _ (Layer W) H.mat + M)
    (z : ℂ) (hz : 0 ≤ z.re) :
    ∃ F : ℝ → Batch I X Y W,
      (∀ σ,F 0 σ = 1) ∧ (∀ σ, HasDerivAt (fun t => F t σ) ((-z) • generator H M σ) 0) ∧
      ∀ n : ℕ, 0 < n → Closed (F (n:ℝ)⁻¹) (2*‖z‖*b/n) := by
  obtain ⟨F,h0,hd,hf⟩ := hs.step z
  refine ⟨fun t σ => ringStep σ (heat H (t*z)) (F t),fun σ => ?_,fun σ => step_deriv H M σ z F h0 hd,?_⟩
  · simp only [Complex.ofReal_zero,zero_mul,heat_zero,h0,step_start]
  intro n hn
  have hu := heat_short H M h hc ((↑(n:ℝ)⁻¹ : ℂ)*z) (by simp [Complex.mul_re];positivity)
  rw [norm_mul,Complex.norm_real,norm_inv,Real.norm_of_nonneg (by positivity)] at hu
  have hk := Closed.of_open I (hf n hn) hu
  convert hk using 1
  ring


end JointAreaLaws.Replica
