import JointAreaLaws.Channel.Assembly

/-! Evaluating the buffer tensor from its two history bases. The buffer gates may be completely general two-window operators. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Kernel
variable {A D C G X Y : Type} [Fintype A] [Fintype D]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ}

theorem bridge_blend (B : Op (X × Y)) (L : A → Op (Fin n → X)) (R : D → Op (Fin n → Y))
    (l : A → ℝ) (r : D → ℝ) (U : Matrix A C ℂ) (V : Matrix D G ℂ) (i : C) (j : G) :
    bridge B (blend l L (conjugate U) i) (blend r R V j) =
      push Uᴴ Vᴴ (Kernel.scale (fun a b => bridge B (L a) (R b)) l r) i j := by
  have hh : joint (blend l L (conjugate U) i) (blend r R V j) =
      ∑ b,∑ a, ((l a:ℂ)*star (U a i)*((r b:ℂ)*V b j)) • joint (L a) (R b) := by
    ext x y
    simp only [joint_entry,blend,conjugate,of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_mul_sum,sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    ring
  rw [bridge,hh]
  ext x y
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,push,
    sheet,Kernel.scale,of_apply,Matrix.mul_apply,conjTranspose_apply,star_star,Finset.sum_mul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  unfold bridge
  ring

def bondStep (B : Op (X × Y)) (L : A → Op X) (R : D → Op Y) :=
  fun a b => B * matKron (L a) (R b)

theorem bridge_wing (B : Op (X × Y)) (L : A → Op X) (R : D → Op Y) (l : A → ℝ) (r : D → ℝ)
    (U : Matrix (Path A n) C ℂ) (V : Matrix (Path D n) G ℂ) (i : C) (j : G) :
    bridge B (wing n l L (conjugate U) i) (wing n r R V j) =
      push Uᴴ Vᴴ (multiply (Kernel.scale (bondStep B L R) l r) n) i j := by
  rw [wing,wing,bridge_blend,multiply_scale]
  have he : (fun a b =>
      bridge B (tensor (L ∘ flat A n a)) (tensor (R ∘ flat D n b))) =
      multiply (bondStep B L R) n := by
    funext a b
    rw [bridge_pure,multiply_eq];rfl
  rw [he]

variable {d : ℕ}

def chain (P : Scan.Small d (X × Y)) (L R : ℕ → Scan.Merge d) :
    ℕ → Scan.Small d (X × Y)
  | 0 => P
  | k+1 => let Q := chain P L R k;Scan.compress (join Q Q) (L k) (R k)

omit [DecidableEq X] [DecidableEq Y] in
theorem chain_eq (P : Scan.Small d (X × Y)) (L R : ℕ → Scan.Merge d) (n : ℕ) :
    chain P L R n = push (Scan.code L n)ᴴ (Scan.code R n)ᴴ (multiply P n) := by
  induction n with
  | zero =>
    change P = push (1 : Op (Fin d))ᴴ (1 : Op (Fin d))ᴴ P
    rw [conjTranspose_one,push_one]
  | succ n ih =>
    change Scan.compress (join (chain P L R n) (chain P L R n)) (L n) (R n) =
      push ((Scan.code L n ⊗ₖ Scan.code L n)*L n)ᴴ ((Scan.code R n ⊗ₖ Scan.code R n)*R n)ᴴ
        (join (multiply P n) (multiply P n))
    rw [ih,Scan.compress,← double,conjTranspose_mul,conjTranspose_mul,conjTranspose_kronecker,
      conjTranspose_kronecker,push_push]

theorem link (B : Op (X × Y)) (L : Fin d → Op X) (R : Fin d → Op Y) (l r : Fin d → ℝ)
    (T S : ℕ → Scan.Level d) (i j : Fin d) :
    bridge B (wing n l L (conjugate (Scan.right T n)) i) (wing n r R (Scan.left S n) j) =
      chain (Kernel.scale (bondStep B L R) l r) (fun a => (T a).right) (fun a => (S a).left)
        n i j := by rw [chain_eq,bridge_wing];rfl


end JointAreaLaws.Channel
