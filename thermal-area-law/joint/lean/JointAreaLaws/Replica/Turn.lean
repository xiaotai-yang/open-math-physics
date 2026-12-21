import JointAreaLaws.Replica.Tensor
import JointAreaLaws.NetworkBound

/-! A repeated network with one twisted bond. Concatenation pairs all hidden labels, including those on the twist. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

structure Turn (X Y : Type) {k : ℕ} (W : Fin k → Type) (α : Type) where
  side : α → α → Op (X × Y)
  mid : (j : Fin k) → α → α → Op (W j)

namespace Turn
variable {I X Y α γ : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
  (P : Turn X Y W α) (Q : Turn X Y W γ)

def cross (σ : Perm I) (s : I → Fin (k+1) → α) (i : I) :=
  cell (P.side (s (σ i) (Fin.last k)) (s i 0))
    (fun j => P.mid j (s i j.castSucc) (s i j.succ))

def eval [Fintype α] (σ : Perm I) := ∑ s,tensor (P.cross σ s)

def fuse : Turn X Y W (α × γ) where
  side x y := P.side x.1 y.1 * Q.side x.2 y.2
  mid j x y := P.mid j x.1 y.1 * Q.mid j x.2 y.2

def Control (A : ℝ) (w : Fin (k+1) → α → ℝ) : Prop :=
  (∀ i s,0 ≤ w i s) ∧
  (∀ x y,opNorm (P.side x y) ≤ w (Fin.last _) x * (A*w 0 y)) ∧
  (∀ i s t,opNorm (P.mid i s t) ≤ w i.castSucc s * w i.succ t)

variable [Fintype α] [Fintype γ]

def zip (I : Type) (k : ℕ) (α γ : Type) :
    (I → Fin (k+1) → α) × (I → Fin (k+1) → γ) ≃ (I → Fin (k+1) → α × γ) where
  toFun p i j := (p.1 i j,p.2 i j)
  invFun u := (fun i j => (u i j).1,fun i j => (u i j).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq X] [DecidableEq Y] [(i : Fin k) → DecidableEq (W i)] in
theorem eval_fuse (σ : Perm I) : (P.fuse Q).eval σ = P.eval σ * Q.eval σ := by
  rw [eval,eval,eval,Matrix.sum_mul]
  simp only [Matrix.mul_sum,tensor_mul]
  rw [← Equiv.sum_comp (zip I k α γ) (fun s => tensor ((P.fuse Q).cross σ s)),Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg tensor (funext fun i =>
    (cell_mul _ _ _ _).symm)

omit [Fintype α] [Fintype γ] in
theorem control_fuse {A B : ℝ} {w : Fin (k+1) → α → ℝ} {v : Fin (k+1) → γ → ℝ}
    (hp : P.Control A w) (hq : Q.Control B v) (ha : 0 ≤ A) :
    (P.fuse Q).Control (A*B) (fun i s => w i s.1 * v i s.2) := by
  refine ⟨fun _ _ => mul_nonneg (hp.1 _ _) (hq.1 _ _),fun x y => ?_,fun i s t => ?_⟩
  · apply (opNorm_mul_le _ _).trans
    apply (mul_le_mul (hp.2.1 _ _) (hq.2.1 _ _) (opNorm_nonneg _)
      (mul_nonneg (hp.1 _ _) (mul_nonneg ha (hp.1 _ _)))).trans_eq
    ring
  apply (opNorm_mul_le _ _).trans
  apply (mul_le_mul (hp.2.2 _ _ _) (hq.2.2 _ _ _) (opNorm_nonneg _)
    (mul_nonneg (hp.1 _ _) (hp.1 _ _))).trans_eq
  ring

def closeNet (U : Op (X × Y)) (V : Net X Y W α) : Turn X Y W α where
  side a b := U * matKron (V.left b) (V.right a)
  mid := V.mid

theorem close_eval (σ : Perm I) (U : Op (X × Y)) (V : Net X Y W α) :
    (closeNet U V).eval σ =
      tensor (fun _ : I => leftOp _ _ U) *
        renameOp (twist X Y W σ.symm) (tensor (fun _ : I => V.eval)) := by
  rw [eval,Net.eval,tensor_sum (fun (_ : I) s => V.term s),map_sum,Matrix.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [Net.term,tensor_twist,tensor_mul]
  apply congrArg tensor;funext i
  rw [← cell_left,cell_mul]
  simp only [Matrix.one_mul]
  rfl

omit [Fintype α] in
theorem close_control {U : Op (X × Y)} {V : Net X Y W α}
    {w : Fin (k+1) → α → ℝ} {A B C : ℝ}
    (h : V.Control 0 A B w) (hu : opNorm U ≤ C) (ha : 0 ≤ A) (_hb : 0 ≤ B) :
    (closeNet U V).Control (C*(A*B)) w := by
  refine ⟨h.nonneg,fun x y => ?_,h.middle⟩
  have hl := h.left y
  have hr := h.right x
  rw [sx_zero] at hl hr
  apply (opNorm_mul_le _ _).trans
  apply (mul_le_mul hu ((op_kron_le _ _).trans (mul_le_mul hl hr
    (opNorm_nonneg _) (mul_nonneg ha (h.nonneg _ _)))) (opNorm_nonneg _)
    ((opNorm_nonneg _).trans hu)).trans_eq
  ring

variable [Nonempty X] [Nonempty Y] [∀ i,Nonempty (W i)]

def scalar := Matrix.of (fun s t => avg (P.side s t))
def bulk (j : Fin k) := Matrix.of (fun s t => avg (P.mid j s t))

omit [DecidableEq X] [DecidableEq Y] [(i : Fin k) → DecidableEq (W i)] in
theorem trace_closed (σ : Perm I) :
    trace (P.eval σ) = (Fintype.card (Space X Y W):ℂ)^Fintype.card I *
      necklace P.scalar P.bulk σ := by
  rw [eval,trace_sum,necklace,Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [tensor_trace,cross,cell_avg,Finset.prod_mul_distrib,prod_const,card_univ,scalar,bulk,of_apply]

end Turn


end JointAreaLaws.Replica
