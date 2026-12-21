import JointAreaLaws.Channel.Elementary

/-! Exposing the two compressed history labels at a core. The left and right edge tensors can be contracted with adjacent buffers independently. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel Process
variable {A B C D X Y Z I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype I] [DecidableEq I]

theorem swap4 {T : Type} [AddCommMonoid T] (f : A → B → C → D → T) :
    ∑ a,∑ b,∑ c,∑ d,f a b c d = ∑ c,∑ d,∑ a,∑ b,f a b c d := by
  let g (p : A × B) (q : C × D) := f p.1 p.2 q.1 q.2
  have he := sum_comm (s := univ) (t := univ) (f := g)
  simp only [Fintype.sum_prod_type,g] at he
  exact he

def blend (l : A → ℝ) (L : A → Op (I → Y)) (U : Matrix A C ℂ) (c : C) :=
  ∑ a,((l a:ℂ)*U a c) • L a

def conjugate (V : Matrix B D ℂ) := Matrix.of fun b d => star (V b d)

theorem joint_entry (U : Op (I → Y)) (V : Op (I → Z)) (x y : I → Y × Z) :
    joint U V x y = U (Prod.fst ∘ x) (Prod.fst ∘ y) * V (Prod.snd ∘ x) (Prod.snd ∘ y) := rfl

omit [Fintype X] [DecidableEq X] in
theorem spread (l : A → ℝ) (r : B → ℝ) (L : A → Op (I → Y)) (R : B → Op (I → Z))
    (U : Matrix A C ℂ) (V : Matrix B D ℂ) (P : Table C D X) (x y : X) :
    (∑ a,∑ b, ((l a:ℂ)*r b*push U V P a b x y) • joint (L a) (R b)) =
      ∑ c,∑ d,P c d x y • joint (blend l L U c) (blend r R (conjugate V) d) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,joint_entry,blend,push,of_apply,
    Matrix.mul_apply,conjTranspose_apply,smul_eq_mul,conjugate,sheet]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [swap4,sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  ring

def wing (n : ℕ) (l : A → ℝ) (L : A → Op Y) (U : Matrix (Path A n) C ℂ) (c : C) :=
  blend (weights l n) (fun a => tensor (L ∘ flat A n a)) U c

def edges (L : A → Op Y) (R : B → Op Z) : Table A B (Y × Z) :=
  fun a b => matKron (L a) (R b)

theorem output_push (n : ℕ) (l : A → ℝ) (r : B → ℝ)
    (L : A → Op Y) (R : B → Op Z) (U : Matrix (Path A n) C ℂ)
    (V : Matrix (Path B n) D ℂ) (P : Table C D X) (x y : X) :
    output (ticks n) x y (mix (events (edges L R) n) (weights l n) (weights r n) (push U V P)) =
      ∑ c,∑ d,P c d x y • joint (wing n l L U c) (wing n r R (conjugate V) d) := by
  rw [output_mix _ _ (ticks_pos n)]
  have he (a : Path A n) (b : Path B n) : tensor (events (edges L R) n a b) =
      joint (tensor (L ∘ flat A n a)) (tensor (R ∘ flat B n b)) :=
    joint_tensor _ _
  simp only [he]
  exact spread _ _ _ _ _ _ _ _ _


end JointAreaLaws.Channel
