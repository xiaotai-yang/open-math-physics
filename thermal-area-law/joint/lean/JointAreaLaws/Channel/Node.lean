import JointAreaLaws.Channel.Local

/-! The weak-node calculation supplies a small central table and two boundary descriptions. The analytic error is measured against the uncompressed elementary step. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel Process
variable {d k n m : ℕ} [NeZero d] {X Y Z A B : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    {t u v δ ε : ℝ}

structure Node (d : ℕ) (X Y Z : Type) where
  mid : Scan.Small d X
  L : Fin d → Op Y
  R : Fin d → Op Z
  l : Fin d → ℝ
  r : Fin d → ℝ
  T : ℕ → Scan.Level d

abbrev Labels (d : ℕ) := Fin d × Fin d

namespace Node

variable (P : Node d X Y Z)

def start := Kernel.scale P.mid P.l P.r
def gate := elementary P.l P.r (edges P.L P.R) P.start

def data (n : ℕ) : Data d (Labels d) X Y Z where
  center j := Scan.values P.start P.T n j.1 j.2
  first j := ⟨P.l,P.L,fun i => (P.T i).left,j.1⟩
  last j := ⟨P.r,P.R,fun i => (P.T i).right,j.2⟩

def result (n : ℕ) :=
  corrected P.l P.r (edges P.L P.R) P.start n (Scan.unpack P.start P.T n)

omit [NeZero d] in
theorem shows (n : ℕ) : Shows ((P.data n).packet n) (P.result n) :=
  shows_compressed _ _ _ _ _ _ _

structure Good (P : Node d (Space A B W) Y Z) (n : ℕ) (t u v δ : ℝ) : Prop where
  scan : Scan.Valid P.start P.T δ n
  transfer : Cost P.mid t
  bound : ∀ a b,‖P.mid a b‖ ≤ exp t
  left : Bounded P.l u
  right : Bounded P.r v
  begin_norm : ∀ a,‖P.L a‖ ≤ 1
  end_norm : ∀ b,‖P.R b‖ ≤ 1

def allowance (n : ℕ) (t u v ε : ℝ) :=
  exp (ticks n*u)*exp (ticks n*v)*(4^n*ε*exp (ticks n*(u+v+t)))

variable {Q : Node d (Space A B W) Y Z}

theorem Good.error (h : Good Q n t u v δ) (hb : Scan.Budget (Space A B W) k n d m (u+v+t) δ ε) :
    Bound history (Q.result n - raw n Q.gate) (allowance n t u v ε) := by
  have he := Scan.compression h.scan h.transfer h.bound h.left h.right hb
  have hw : ∀ a b, ‖edges Q.L Q.R a b‖ ≤ 1 := fun a b =>
    (op_kron_le _ _).trans (mul_le_one₀ (h.begin_norm a) (norm_nonneg _) (h.end_norm b))
  exact (correction_error Q.l Q.r _ Q.start n _ hw h.left h.right).mono
    (mul_le_mul_of_nonneg_left he.2.2.1 (by positivity))

theorem Good.local_bound (h : Good Q n t u v δ)
    (hb : Scan.Budget (Space A B W) k n d m (u+v+t) δ ε) (j : Labels d) :
    ‖(Q.data n).center j‖ ≤ Fintype.card (Space A B W) * exp (ticks n*(u+v+t)) := by
  have he := Scan.compression h.scan h.transfer h.bound h.left h.right hb
  let M := Scan.values Q.start Q.T n
  apply le_trans _ he.2.2.2
  change ‖M j.1 j.2‖ ≤ size M
  apply le_of_sq_le_sq _ (size_nn _)
  rw [size_sq]
  exact (single_le_sum (f := fun i => ‖M j.1 i‖^2) (fun _ _ => sq_nonneg _) (mem_univ j.2)).trans
    (single_le_sum (f := fun a => ∑ b,‖M a b‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j.1))

end Node


end JointAreaLaws.Channel
