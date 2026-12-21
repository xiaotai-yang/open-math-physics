import JointAreaLaws.Numeric.Size

/-! Any contraction tree built by the integer block algorithm. The accounting includes leaf discretization and every rounded multiplication. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Port
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {P Q : Block J} {L R : List (Source J)} {p q : ℕ} {C Z : ℝ}

structure Leaf (p q : ℕ) (A : Source J) (P : Block J) : Prop where
  small : P.Small p
  power : P.power.natAbs ≤ q
  accuracy : ∃ i j,∀ a b, ‖(P.value-A.matrix) a b‖ ≤ 4/2^(p/2) * ‖A.raw i j‖

inductive Tree (p q : ℕ) : List (Source J) → Block J → Prop
  | leaf {A P} : Leaf p q A P → Tree p q [A] P
  | node {L R P Q} : Tree p q L P → Tree p q R Q → Tree p q (L++R) (P.mul Q p)

namespace Tree

omit [Nonempty J] in
theorem nonempty (h : Tree p q L P) : L ≠ [] := by
  induction h <;> simp_all

omit [Nonempty J] in
theorem small (h : Tree p q L P) : P.Small p := by
  cases h with
  | leaf h => exact h.small
  | node _ _ => exact Block.mul_small _ _ _

theorem magnitude (h : Tree p q L P) :
    P.power.natAbs + Block.stepBits J p ≤ L.length * (q+Block.stepBits J p) := by
  induction h with
  | leaf h => simpa using Nat.add_le_add_right h.power (Block.stepBits J p)
  | node h g ih ig =>
    have := Block.power_mul h.small g.small
    rw [List.length_append,Nat.add_mul];omega

def growth (J : Type) [Fintype J] (C : ℝ) (p m : ℕ) := (2*(m:ℝ)-1)*charge J C (4/2^(p/2))

theorem certified (h : Tree p q L P) (hp : 0 < p) (hc : 0 ≤ C) :
    Close L P.value C (growth J C p L.length) := by
  induction h with
  | @leaf A P h =>
    obtain ⟨i,j,he⟩ := h.accuracy
    simpa [growth,show (2:ℝ)-1 = 1 by norm_num] using (input (C := C) A (by positivity : (0:ℝ) ≤ 4/2^(p/2)) he)
  | node h g ih ig =>
    refine (ih.block ig (node h g).nonempty hp hc).mono ?_
    rw [List.length_append]
    have he : charge J C (4/2^p) ≤ charge J C (4/2^(p/2)) := by
      unfold charge
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self p 2))) (sq_nonneg _)
    unfold growth;rw [Nat.cast_add];linarith

theorem absolute {m : ℕ} (hm : 0 < m) (A : Fin m → Source J)
    (h : Tree p q (List.ofFn A) P) (hp : 0 < p)
    (hc : 1 ≤ C) (hz : 0 ≤ Z)
    (hg : Guard (finRotate m) (fun i => (A i).row) (fun i => (A i).raw) C Z) :
    ‖trace P.value - trace (List.ofFn (fun i => (A i).matrix)).prod‖ ≤
      (exp (growth J C p m)-1)*Z := by
  have he := Close.trace_error hm A hc hz hg (h.certified hp (zero_le_one.trans hc))
  rw [List.length_ofFn,usual,List.map_ofFn] at he
  exact he

theorem linear {m : ℕ} (hm : 0 < m) (A : Fin m → Source J)
    (h : Tree p q (List.ofFn A) P) (hp : 0 < p)
    (hc : 1 ≤ C) (hz : 0 ≤ Z)
    (hg : Guard (finRotate m) (fun i => (A i).row) (fun i => (A i).raw) C Z)
    {δ : ℝ} (hd : growth J C p m ≤ δ) (hd' : δ ≤ 1/2) :
    ‖trace P.value - trace (List.ofFn (fun i => (A i).matrix)).prod‖ ≤ 2*δ*Z := by
  apply (absolute hm A h hp hc hz hg).trans
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hδ : 0 ≤ δ := le_trans (by
    rw [growth];exact mul_nonneg (by linarith) (by unfold charge;positivity)) hd
  exact mul_le_mul_of_nonneg_right (by linarith [(exp_le_exp.mpr hd).trans (Process.small_exp hδ hd')]) hz

end Tree


end JointAreaLaws.Numeric
