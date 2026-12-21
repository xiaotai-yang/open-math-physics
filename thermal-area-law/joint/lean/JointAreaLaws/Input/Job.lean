import JointAreaLaws.Input.Long

/-! Uniform problem families and the relation between the selected integer width and the two rates in the manuscript. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Rates
structure Mode where
  fast : Bool
  c : ℝ
  hc : 0 ≤ c
  a : ℕ
  L : ℕ
  large : 1000 ≤ L
  limit : c+2 ≤ L

def Mode.accepts (M : Mode) (s : ℝ) := M.fast = true → |s| ≤ M.c
def Mode.rate (M : Mode) (b s x : ℝ) :=
  if M.fast then fastScale b x else whole b s x

structure Job (M : Mode) (d R k : ℕ) extends Experiment d R k where
  ε : ℝ
  ask : Requested M.a Λ.length b (b*s) ε p q
  accepts : M.accepts s

variable {M : Mode} {d R k : ℕ}

theorem Mode.factor_min (M : Mode) : 200 ≤ factor M.a M.c := by
  unfold factor;linarith [M.hc,Nat.cast_nonneg (α := ℝ) M.a]

namespace Job
variable (j : Job M d R k)

def x := accuracyScale j.Λ.length j.ε
def B := beta j.p j.b
def T := time j.p (j.b*j.s)
def u := choose M.fast j.p j.B j.T
def r := 2^j.u
def n := j.Λ.length

theorem bpos : (0:ℝ) < j.B := beta_pos j.p j.positive
theorem npos : 0 < j.n := Nat.succ_pos _
theorem nbig : 1 ≤ (j.n:ℝ) := j.ask.sites
theorem rate_min : 1/2 ≤ M.rate j.b j.s j.x := by
  unfold Mode.rate
  split
  · exact (growth j.positive j.ask.x_min).min
  exact le_trans (by norm_num) (whole_min j.ask)

theorem conditions {w : ℕ}
    (hw : 10*factor M.a M.c * M.rate j.b j.s j.x ≤ w) :
    Ready M.fast j.p j.B j.T w := by
  cases he : M.fast
  · apply long_ready j.ask
    have hm : factor M.a 0 ≤ factor M.a M.c := by unfold factor;linarith [M.hc]
    simp only [Mode.rate,he,Bool.false_eq_true,if_false] at hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num))
      (zero_le_one.trans (whole_min j.ask))).trans hw
  simp only [Mode.rate,he,if_true] at hw
  exact (growth j.positive j.ask.x_min).ready M.factor_min j.positive (beta_max j.p j.b)
    (fast_precision j.ask (j.accepts he)) hw

theorem search :
    Ready M.fast j.p j.B j.T j.u ∧ (j.u:ℝ) ≤ (10*factor M.a M.c+2)*M.rate j.b j.s j.x := by
  have he := choose_spec (j.conditions (Nat.le_ceil _))
  refine ⟨he.1,?_⟩
  have hp := j.rate_min
  have hk := M.factor_min
  have hw := Nat.ceil_lt_add_one (by nlinarith :
    0 ≤ 10*factor M.a M.c * M.rate j.b j.s j.x)
  have hl := Nat.cast_le (α := ℝ) |>.mpr he.2
  unfold u;linarith

def plan : Plan :=
  ⟨M.L,j.u,j.p,M.large,j.search.1.1.1.1,j.search.1.1.1.2⟩

theorem wide : 100 ≤ j.u := j.plan.wide
theorem width : (100:ℝ) ≤ j.u := j.plan.wideR
theorem cold : (j.B:ℝ) ≤ (j.u:ℝ)^2 := j.search.1.1.2
theorem prec : j.p ≤ j.u^2 := j.plan.accuracy
theorem rate : (j.u:ℝ) ≤ (10*factor M.a M.c+2)*M.rate j.b j.s j.x := j.search.2

theorem bounded (h : M.fast = true) :
    (j.B:ℝ)*j.p ≤ (j.u:ℝ)^3 ∧ |(j.T:ℝ)| ≤ (M.c+1)*j.B :=
  ⟨by simpa only [h,if_true] using j.search.1.2,fast_time _ j.positive (j.accepts h)⟩

theorem long (h : M.fast = false) :
    j.p ≤ j.u ∧ 2*(j.T:ℝ)^2 ≤ (1+j.B)*(j.u:ℝ)^2 := by
  simpa only [h,Bool.false_eq_true,if_false] using j.search.1.2

theorem r_le : (j.r:ℝ) ≤ exp j.u := by
  rw [r,Nat.cast_pow,Nat.cast_ofNat];exact bit_upper le_rfl

theorem n_le : (j.n:ℝ) ≤ exp j.p :=
  (show (j.n:ℝ) ≤ (2:ℝ)^j.p by exact_mod_cast j.length_le.le).trans (bit_upper le_rfl)

end Job

variable {I : Type} (f : I → Job M d R k)

theorem small_u : Small (fun i => (f i).r) (fun i => (f i).u) :=
  (Small.bound _).mono fun _ => Nat.lt_two_pow_self.le

theorem small_p : Small (fun i => (f i).r) (fun i => (f i).p) :=
  ((small_u f).pow 2).mono fun i => (f i).prec

theorem size_n : Size (fun i => (f i).r) (fun i => (f i).n) :=
  Source.size (S := fun i => (f i).toSource) (small_p f)

theorem job_valid : TimeValid d (fun i => (f i).r) (fun i => (f i).n) (fun i => (f i).run) :=
  Experiment.valid (E := fun i => (f i).toExperiment) (small_p f)

theorem chain_valid : Valid d (fun i => (f i).r) (fun i => (f i).n) (fun i => (f i).chain) :=
  (job_valid f).basic


end JointAreaLaws.Input
