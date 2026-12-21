import JointAreaLaws.Channel.Circuit
import JointAreaLaws.Scan.Compress

/-! The expanded weak step, its output, and the correction represented by the compressed central table. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Kernel
variable {A B X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype A] [Fintype B]

def elementary (l : A → ℝ) (r : B → ℝ) (W : Table A B Y) (M : Table A B X) :=
  ∑ a,∑ b, ((l a:ℂ)*r b) • matKron (M a b) (W a b)

def events (W : Table A B Y) (n : ℕ) (a : Path A n) (b : Path B n) (i : Fin (ticks n)) :=
  W (flat A n a i) (flat B n b i)

def raw (n : ℕ) (P : Op (X × Y)) := tensor (fun _ : Fin (ticks n) => P)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem expansion (l : A → ℝ) (r : B → ℝ) (W : Table A B Y) (M : Table A B X) (n : ℕ) :
    raw n (elementary l r W M) =
      ∑ a,∑ b,((weights l n a:ℂ)*weights r n b) •
        pure (fun i => M (flat A n a i) (flat B n b i)) (events W n a b) := by
  simp only [raw,elementary]
  rw [Replica.tensor_sum (fun _ a => ∑ b,((l a:ℂ)*r b) • matKron (M a b) (W a b)),
    ← (flat A n).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [Replica.tensor_sum (fun i b => ((l (flat A n a i):ℂ)*r b) •
    matKron (M (flat A n a i) b) (W (flat A n a i) b)),← (flat B n).sum_comp]
  refine sum_congr rfl fun b _ => ?_
  ext x y
  simp only [tensor_entry,pure,events,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,
    weights_eq,Complex.ofReal_prod]

omit [Fintype Y] [DecidableEq Y] in
theorem output_raw (l : A → ℝ) (r : B → ℝ) (W : Table A B Y) (M : Table A B X)
    (n : ℕ) (x y : X) :
    output (ticks n) x y (raw n (elementary l r W M)) =
      output (ticks n) x y (mix (events W n) (weights l n) (weights r n) (multiply M n)) := by
  rw [expansion,output_mix _ _ (ticks_pos _)]
  simp only [map_sum,map_smul,output_pure,multiply_eq,smul_smul]

def corrected (l : A → ℝ) (r : B → ℝ) (W : Table A B Y) (M : Table A B X)
    (n : ℕ) (Q : Table (Path A n) (Path B n) X) :=
  raw n (elementary l r W M) + mix (events W n) (weights l n) (weights r n) (Q - multiply M n)

omit [Fintype Y] [DecidableEq Y] in
theorem output_corrected (l : A → ℝ) (r : B → ℝ) (W : Table A B Y) (M : Table A B X)
    (n : ℕ) (Q : Table (Path A n) (Path B n) X) (x y : X) :
    output (ticks n) x y (corrected l r W M n Q) =
      output (ticks n) x y (mix (events W n) (weights l n) (weights r n) Q) := by
  rw [corrected,map_add,output_raw,mix_sub _ _ _ _ _ (ticks_pos _),map_sub,add_sub_cancel]

theorem correction_error [Nonempty X] (l : A → ℝ) (r : B → ℝ) (W : Table A B Y) (M : Table A B X)
    (n : ℕ) (Q : Table (Path A n) (Path B n) X) (hW : ∀ a b,‖W a b‖ ≤ 1)
    {u v : ℝ} (hl : Bounded l u) (hr : Bounded r v) :
    Bound history (corrected l r W M n Q - raw n (elementary l r W M))
      (exp (ticks n*u)*exp (ticks n*v)*size (Q-multiply M n)) := by
  rw [corrected,add_sub_cancel_left]
  exact mix_bound _ _ (ticks_pos _) (fun _ _ _ => hW _ _)
    (exp_pos _).le (exp_pos _).le (hl.repeat _) (hr.repeat _)


end JointAreaLaws.Channel
