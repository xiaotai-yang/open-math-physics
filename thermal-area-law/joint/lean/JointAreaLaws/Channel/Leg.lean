import JointAreaLaws.Channel.Link

/-! A single representation for each edge, including the case in which the central evolution is absent. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel
variable {d n : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

structure Leg (d : ℕ) (X : Type) where
  weight : Fin d → ℝ
  gate : Fin d → Op X
  level : ℕ → Scan.Merge d
  index : Fin d

namespace Leg

def forward (E : Leg d X) (n : ℕ) :=
  wing n E.weight E.gate (Scan.code E.level n) E.index

def backward (E : Leg d X) (n : ℕ) :=
  wing n E.weight E.gate (conjugate (Scan.code E.level n)) E.index

def table (B : Op (X × Y)) (E : Leg d X) (F : Leg d Y) (n : ℕ) :=
  chain (Kernel.scale (bondStep B E.gate F.gate) E.weight F.weight) E.level F.level n

theorem pair (B : Op (X × Y)) (E : Leg d X) (F : Leg d Y) (n : ℕ) :
    bridge B (E.backward n) (F.forward n) = table B E F n E.index F.index := by
  rw [backward,forward,bridge_wing,table,chain_eq]

variable [NeZero d]

def idle (d : ℕ) [NeZero d] (X : Type) [DecidableEq X] : Leg d X where
  weight a := if a = 0 then 1 else 0
  gate _ := 1
  level _ := Matrix.of fun p j => if p = (0,0) ∧ j = 0 then 1 else 0
  index := 0

def blank (d : ℕ) [NeZero d] : ∀ n,Path (Fin d) n
  | 0 => (0:Fin d)
  | n+1 => (blank d n,blank d n)

omit [Fintype X] in
theorem weight_blank (a : Path (Fin d) n) :
    weights (idle d X).weight n a = if a = blank d n then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change weights (idle d X).weight n (Prod.fst a) * weights (idle d X).weight n (Prod.snd a) =
      if (a : Path (Fin d) n × Path (Fin d) n) = (blank d n,blank d n) then 1 else 0
    have he : a = (blank d n,blank d n) ↔ Prod.fst a = blank d n ∧ Prod.snd a = blank d n :=
      Prod.ext_iff
    simp only [ih,he,ite_and,ite_mul,one_mul,zero_mul]

omit [Fintype X] in
theorem code_blank (n : ℕ) :
    Scan.code (idle d X).level n (blank d n) 0 = 1 := by
  induction n with
  | zero => exact Matrix.one_apply_eq _
  | succ n ih =>
    let M := Scan.code (idle d X).level n
    change ((M ⊗ₖ M) * (idle d X).level n) (blank d n,blank d n) 0 = 1
    rw [Matrix.mul_apply,sum_eq_single (0,0)]
    · change M (blank d n) 0 * M (blank d n) 0 * 1 = 1
      rw [show M (blank d n) 0 = 1 from ih];simp
    · intro p _ hp;simp [idle,hp]
    simp

omit [Fintype X] in
theorem idle_wing (U : Matrix (Path (Fin d) n) (Fin d) ℂ)
    (hu : U (blank d n) 0 = 1) :
    wing n (idle d X).weight (idle d X).gate U (idle d X).index = 1 := by
  rw [wing,blend,sum_eq_single (blank d n)]
  · rw [weight_blank,if_pos rfl,show (idle d X).index = 0 from rfl,hu]
    simp [idle,Function.comp_def,tensor_one]
  · intro p _ hp;rw [weight_blank,if_neg hp];simp
  simp

omit [Fintype X] in
theorem forward_idle (n : ℕ) : (idle d X).forward n = 1 :=
  idle_wing _ (code_blank n)
omit [Fintype X] in
theorem backward_idle (n : ℕ) : (idle d X).backward n = 1 :=
  idle_wing _ (by rw [conjugate,of_apply,code_blank];simp)

end Leg


end JointAreaLaws.Channel
