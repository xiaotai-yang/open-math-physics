import JointAreaLaws.Shadow.Interim
import JointAreaLaws.Channel.Leg

/-! Numerical range of the connecting operator at every level, including the special identity leg for a removed group. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Kernel Channel CkgGap
variable {d n m k j : ℕ} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {E : Leg d X} {F : Leg d Y} {a b t u v δ ε : ℝ}

structure LegBound (n : ℕ) (E : Leg d X) (u : ℝ) : Prop where
  label : Bounded E.weight u
  gate : ∀ i,‖E.gate i‖ ≤ 1
  code : ∀ k ≤ n,opNorm (Scan.code E.level k) ≤ 1

theorem LegBound.idle [NeZero d] [Nonempty X] (hu : 0 ≤ u) :
    LegBound n (Leg.idle d X) u := by
  constructor
  · unfold Bounded
    simp only [Leg.idle,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),one_pow,sum_ite_eq',
      mem_univ,if_true]
    exact one_le_pow₀ (one_le_exp hu)
  · intro i;exact norm_one.le
  intro k hk
  clear hk
  induction k with
  | zero => exact opNorm_one.le
  | succ k ih =>
    rw [Scan.code]
    apply (opNorm_mul_le _ _).trans
    refine mul_le_one₀ (twice ih) (opNorm_nonneg _) ?_
    apply (op_le_hs _).trans
    apply le_of_sq_le_sq _ zero_le_one
    rw [matHsNorm_sq,matHsNormSq_eq_sum]
    simp [Leg.idle,ite_and,apply_ite norm]

theorem multiply_size {A B : Type} [Fintype A] [Fintype B] (P : Table A B X)
    (h : size P ≤ exp t) (k : ℕ) : size (multiply P k) ≤ exp (ticks k*t) := by
  induction k with
  | zero =>
    rw [ticks,Nat.cast_one,one_mul];exact h
  | succ k ih =>
    rw [multiply,ticks,Nat.cast_add,add_mul,exp_add]
    exact (size_join _ _).trans (mul_le_mul ih ih (size_nn _) (exp_pos _).le)

theorem table_size (he : LegBound n E u) (hf : LegBound n F v) {B : Op (X × Y)}
    (hb : ‖B‖ ≤ exp t) (hs : 0 ≤ u+v+t) (hj : j ≤ n) :
    size (Leg.table B E F j) ≤ Fintype.card (X × Y)*exp (ticks n*(u+v+t)) := by
  have hk (a b) : ‖bondStep B E.gate F.gate a b‖ ≤ exp t := by
    have hw := (op_kron_le (E.gate a) (F.gate b)).trans
      (mul_le_one₀ (he.gate a) (norm_nonneg _) (hf.gate b))
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans hb)
  rw [Leg.table,chain_eq]
  have hl := (opNorm_conjTranspose _).trans_le (he.code j hj)
  have hr := (opNorm_conjTranspose _).trans_le (hf.code j hj)
  have hm := multiply_size _ (scaled_size hk he.label hf.label) j
  exact (size_push hl hr _).trans (mul_le_mul_of_nonneg_left
    (hm.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (time_mono hj) hs))) (by positivity))

variable [NeZero d] {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] {W : Fin k → Type}
    [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    {Q : Node d (Space A B W) X Y}

theorem node_legs (h : Q.Good n t u v δ)
    (hb : Scan.Budget (Space A B W) k n d m (u+v+t) δ ε) (p : Labels d) :
    LegBound n ((Q.data n).first p) u ∧ LegBound n ((Q.data n).last p) v := by
  have hh (j : ℕ) (hj : j ≤ n) :=
    Scan.compression (T := Q.T) (n := j) (M := Q.mid) (l := Q.l) (r := Q.r)
      (fun i hi => h.scan i (hi.trans_le hj)) h.transfer h.bound h.left h.right (shorten hb hj)
  exact ⟨⟨h.left,h.begin_norm,fun j hj => (hh j hj).1⟩,
    ⟨h.right,h.end_norm,fun j hj => (hh j hj).2.1⟩⟩


end JointAreaLaws.Shadow
