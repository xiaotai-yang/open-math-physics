import JointAreaLaws.Transfer
import JointAreaLaws.Schatten
import JointAreaLaws.Strip

/-!
A chain of local matrices, with two exterior factors. A virtual index on
each bond is summed independently. Multiplication pairs the virtual indices
and multiplies the weights. The estimate uses no bound on virtual dimension.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Matrix Finset Real
open scoped Kronecker

variable {ι κ α γ : Type} {k : ℕ} {W : Fin k → Type}

abbrev Layer (W : Fin k → Type) := (r : Fin k) → W r
abbrev Space (ι κ : Type) (W : Fin k → Type) := (ι × κ) × Layer W

def word (L : Op ι) (R : Op κ) (T : ∀ i, Op (W i)) : Op (Space ι κ W) :=
  Matrix.of fun a b => L a.1.1 b.1.1 * R a.1.2 b.1.2 * ∏ r, T r (a.2 r) (b.2 r)

variable [Fintype ι] [Fintype κ] [∀ i, Fintype (W i)]

theorem word_mul (L L' : Op ι) (R R' : Op κ) (T T' : ∀ i, Op (W i)) :
    word L R T * word L' R' T' = word (L * L') (R * R') (fun i => T i * T' i) := by
  ext a b
  simp only [word,of_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Fintype.prod_sum (fun (i : Fin k) (j : W i) => T i (a.2 i) j * T' i j (b.2 i))]
  rw [Finset.sum_mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

structure Net (ι κ : Type) (W : Fin k → Type) (α : Type) where
  left : α → Op ι
  right : α → Op κ
  mid : (i : Fin k) → α → α → Op (W i)

namespace Net

variable (P : Net ι κ W α) (Q : Net ι κ W γ)

def term (s : Fin (k+1) → α) :=
  word (P.left (s 0)) (P.right (s (Fin.last k))) (fun i => P.mid i (s i.castSucc) (s i.succ))

def eval [Fintype α] := ∑ s, P.term s

def fuse : Net ι κ W (α × γ) where
  left a := P.left a.1 * Q.left a.2
  right a := P.right a.1 * Q.right a.2
  mid i a b := P.mid i a.1 b.1 * Q.mid i a.2 b.2

variable [Fintype α] [Fintype γ]

theorem eval_fuse : (P.fuse Q).eval = P.eval * Q.eval := by
  rw [eval,eval,eval,Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  let e : (Fin (k+1) → α × γ) ≃ (Fin (k+1) → α) × (Fin (k+1) → γ) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  rw [← Fintype.sum_prod_type (fun t => P.term t.1 * Q.term t.2)]
  exact Fintype.sum_equiv e _ _ fun s => (word_mul _ _ _ _ _ _).symm

def block (X : Op (Space ι κ W)) (a b : Layer W) : Op (ι × κ) :=
  Matrix.of fun i j => X (i,a) (j,b)

omit [Fintype ι] [Fintype κ] [∀ i, Fintype (W i)] in
theorem block_eval (a b : Layer W) :
    block P.eval a b = ∑ s : Fin (k+1) → α,
      (∏ r, P.mid r (s r.castSucc) (s r.succ) (a r) (b r)) •
        matKron (P.left (s 0)) (P.right (s (Fin.last k))) := by
  ext i j
  simp only [block, eval, term, word, of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul,matKron]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [∀ i, Fintype (W i)] in
theorem block_transfer {n : Type} (a b : Layer W) (L : n → Op ι) (R : n → Op κ) :
    sectionMatrix (block P.eval a b) L R =
      transfer (Matrix.of fun i s => trace (L i * P.left s))
        (fun r => Matrix.of fun s t => P.mid r s t (a r) (b r))
        (Matrix.of fun t j => trace (R j * P.right t)) := by
  ext i j
  rw [transfer_apply,sectionMatrix,of_apply,block_eval,Matrix.mul_sum,trace_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,matKron_mul,matKron_trace]
  simp only [of_apply]
  ring

variable [DecidableEq ι] [DecidableEq κ] [∀ i, DecidableEq (W i)]

structure Control (x A B : ℝ) (w : Fin (k+1) → α → ℝ) : Prop where
  nonneg : ∀ i s, 0 ≤ w i s
  left : ∀ s, sx x (P.left s) ≤ A * w 0 s
  right : ∀ s, sx x (P.right s) ≤ B * w (Fin.last k) s
  middle : ∀ i s t, opNorm (P.mid i s t) ≤ w i.castSucc s * w i.succ t

def weightCost (w : Fin (k+1) → α → ℝ) := ∏ i, ∑ s, (w i s)^2

theorem weightCost_nonneg (w : Fin (k+1) → α → ℝ) : 0 ≤ weightCost w := by
  unfold weightCost; positivity

theorem weightCost_fuse (w : Fin (k+1) → α → ℝ) (v : Fin (k+1) → γ → ℝ) :
    weightCost (fun i (s : α × γ) => w i s.1 * v i s.2) =
      weightCost w * weightCost v := by
  simp only [weightCost,Fintype.sum_prod_type,mul_pow, ← Finset.mul_sum,
    ← Finset.sum_mul,Finset.prod_mul_distrib]

variable {P Q} {x y A B C D : ℝ} {w : Fin (k+1) → α → ℝ} {v : Fin (k+1) → γ → ℝ}

omit [Fintype α] [Fintype γ] in
theorem Control.fuse (hp : P.Control x A B w) (hq : Q.Control y C D v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (P.fuse Q).Control (x+y) (A*C) (B*D) (fun i s => w i s.1 * v i s.2) := by
  constructor
  · exact fun i s => mul_nonneg (hp.nonneg _ _) (hq.nonneg _ _)
  · intro s
    apply (sx_mul hx hy h _ _).trans
    rw [mul_mul_mul_comm A]
    exact mul_le_mul (hp.left _) (hq.left _) (sx_nonneg _ _) (mul_nonneg ha (hp.nonneg _ _))
  · intro s
    apply (sx_mul hx hy h _ _).trans
    rw [mul_mul_mul_comm B]
    exact mul_le_mul (hp.right _) (hq.right _) (sx_nonneg _ _) (mul_nonneg hb (hp.nonneg _ _))
  · intro i s t
    apply (opNorm_mul_le _ _).trans
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hp.middle _ _ _) (hq.middle _ _ _) (opNorm_nonneg _)
      (mul_nonneg (hp.nonneg _ _) (hp.nonneg _ _))

theorem Control.det [Nonempty ι] [Nonempty κ] {n : Type}
    [Fintype n] [DecidableEq n] [Nonempty n] (hp : P.Control x A B w)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (a b : Layer W) (L : n → Op ι) (R : n → Op κ)
    (hl : ∀ i, unitBall (1-x) (L i)) (hr : ∀ j, unitBall (1-x) (R j)) :
    ‖(sectionMatrix (block P.eval a b) L R).det‖ ≤
      (A * B * weightCost w / √(Fintype.card n:ℝ)^k) ^ Fintype.card n := by
  classical
  rw [block_transfer]
  apply weighted_transfer _ _ _ w ha hb
  · intro i s
    exact (trace_pair_le hx hx' _ _).trans ((mul_le_of_le_one_left (sx_nonneg _ _)
      ((unitBall_iff _ _).mp (hl i))).trans (hp.left s))
  · intro s j
    exact (trace_pair_le hx hx' _ _).trans ((mul_le_of_le_one_left (sx_nonneg _ _)
      ((unitBall_iff _ _).mp (hr j))).trans (hp.right s))
  · intro i s t
    exact (Gibbs.entry_le_norm (P.mid i s t) (a i) (b i)).trans (hp.middle i s t)

end Net
end JointAreaLaws
