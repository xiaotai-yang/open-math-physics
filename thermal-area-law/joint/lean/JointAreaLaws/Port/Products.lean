import JointAreaLaws.Port.Operations
import JointAreaLaws.Emit.All

/-! Wiring a physical transfer into a larger product. The inactive label of a probe carries the identity. -/
noncomputable section
namespace JointAreaLaws.Port
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Loop
variable {I J K X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X]
    {p : Perm I} {a b C D M N : ℝ}

structure Operator (I J X : Type) where
  weights : I → J → ℂ
  terms : I → Tile J X
  idle : J

namespace Operator

def value (P : Operator I J X) (p : Perm I) := evaluate p (gate P.weights P.terms)

def pair (P : Operator I J X) (Q : Operator I K X) : Operator I (J × K) X :=
  ⟨combine P.weights Q.weights,fun i => product (P.terms i) (Q.terms i),(P.idle,Q.idle)⟩

def adjoint (P : Operator I J X) : Operator I J X := ⟨star P.weights,fun i => adj (P.terms i),P.idle⟩

def idleEntry (P : Operator I J X) (i : I) := P.terms i P.idle P.idle

def probe (V : I → Op X) : Operator I Bool X where
  weights _ a := if a then 0 else 1
  terms i a _ := if a then 1 else V i
  idle := true

omit [DecidableEq J] [DecidableEq K] [DecidableEq X] [Nonempty X] in
theorem pair_value (P : Operator I J X) (Q : Operator I K X) (p : Perm I) :
    (P.pair Q).value p = P.value p * Q.value p := by
  rw [value,value,value,pair,gate_product,evaluate_product]

omit [DecidableEq J] [Fintype X] [DecidableEq X] [Nonempty X] in
theorem adjoint_value (P : Operator I J X) (p : Perm I) :
    P.adjoint.value p = (P.value p)ᴴ := by
  have he : gate P.adjoint.weights P.adjoint.terms =
      (fun i => adj (gate P.weights P.terms i)) := by
    funext i x y;simp [gate,adjoint,adj,conjTranspose_smul]
  rw [value,he,evaluate_adj];rfl

omit [Fintype X] [Nonempty X] in
theorem probe_value (V : I → Op X) (p : Perm I) : (probe V).value p = tensor V := by
  rw [value,evaluate,sum_eq_single (fun _ => false)]
  · simp [probe,gate]
  · intro f _ hf
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
    ext x y
    rw [tensor_entry]
    exact prod_eq_zero (mem_univ i) (by cases he : f i <;> simp [probe,gate,he] at hi ⊢)
  simp

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [DecidableEq X] [Nonempty X] in
theorem pair_idle (P : Operator I J X) (Q : Operator I K X) (i : I) :
    (P.pair Q).idleEntry i = P.idleEntry i * Q.idleEntry i := rfl
omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] [Nonempty X] in
theorem adjoint_idle (P : Operator I J X) (i : I) :
    P.adjoint.idleEntry i = (P.idleEntry i)ᴴ := rfl
omit [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] in
theorem probe_idle (V : I → Op X) (i : I) : (probe V).idleEntry i = 1 := rfl

structure Limit (P : Operator I J X) (p : Perm I) (a C M b : ℝ) : Prop where
  weights : ∀ i j,‖P.weights i j‖ ≤ 1
  entries : ∀ i j k,‖P.terms i j k‖ ≤ b
  physical : Physical p P.weights P.terms P.idle a C M

variable {P : Operator I J X} {Q : Operator I K X} {u v : ℝ}

omit [Nonempty X] in
theorem Limit.pair (h : Limit P p a C M u) (g : Limit Q p b D N v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    Limit (P.pair Q) p (a+b) (C*D) (M*N) (u*v) := by
  refine ⟨?_,?_,h.physical.product g.physical ha hb hab⟩
  · intro i j;change ‖P.weights i j.1 * Q.weights i j.2‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (h.weights _ _) (norm_nonneg _) (g.weights _ _)
  intro i j k
  have hu := h.entries i j.1 k.1
  exact (norm_mul_le _ _).trans (mul_le_mul hu (g.entries i j.2 k.2)
    (norm_nonneg _) ((norm_nonneg _).trans hu))

omit [Nonempty X] in
theorem Limit.adjoint (h : Limit P p a C M u) : Limit P.adjoint p a C M u := by
  exact ⟨fun i j => by simpa [Operator.adjoint] using h.weights i j,
    fun i j k => by simpa [Operator.adjoint,adj,l2_opNorm_conjTranspose] using h.entries i j k,
    h.physical.adjoint⟩

theorem probe_limit {V : I → Op X} (p : Perm I) (h : ∀ i,‖V i‖ ≤ 1) :
    Limit (probe V) p 0 1 1 1 := by
  refine ⟨?_,?_,?_⟩
  · intro i j;cases j <;> simp [probe]
  · intro i j k;cases j <;> simp [probe,h]
  intro S f g
  let z i := decide (i ∈ S)
  rw [evaluate,sum_eq_single z]
  · rw [sx_zero,one_pow,one_mul]
    refine (Emit.tensor_norm (fun _ => 1) (fun _ => zero_lt_one) ?_).trans (by simp)
    intro i
    by_cases hi : i ∈ S
    · cases he : g i <;> simp [modify,Boundary.openTile,z,probe,hi,Boundary.atLabel,he,h]
    simp [modify,Boundary.openTile,z,probe,hi,Boundary.atLabel,h]
  · intro a _ ha
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    ext x y;rw [tensor_entry]
    refine prod_eq_zero (mem_univ i) ?_
    by_cases hs : i ∈ S <;> cases he : a i <;>
      simp [modify,Boundary.openTile,z,probe,hs,he] at hi ⊢
  simp

end Operator


end JointAreaLaws.Port
