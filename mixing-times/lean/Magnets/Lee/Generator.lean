import Magnets.Lee.Limit

/-! # The generators of the real closed Lee–Yang semigroup -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y : Λ} {A B C D : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

def Generator (s : ι → ℝ) (A : Op (Bits Λ)) : Prop :=
  ∃ F : ℝ → Op (Bits Λ), F 0 = 1 ∧ HasDerivAt F A 0 ∧ ∀ t, 0 ≤ t → Network s (F t)

namespace Generator
lemma zero (h : Signs s) : Generator (Λ:=Λ) s 0 :=
  ⟨fun _ => 1,rfl,hasDerivAt_const _ _,fun _ _ => Network.one h⟩

lemma add (a : Generator s A) (b : Generator s B) : Generator s (A+B) := by
  obtain ⟨F,i,f,p⟩ := a
  obtain ⟨G,j,g,q⟩ := b
  refine ⟨F*G,by simp [i,j],?_,fun t r => (p t r).mul (q t r)⟩
  simpa only [i,j,one_mul,mul_one] using f.mul g

lemma sum (h : Signs s) {κ : Type} (L : Finset κ) (Y : κ → Op (Bits Λ))
    (p : ∀ x ∈ L, Generator s (Y x)) : Generator s (∑ i ∈ L, Y i) := by
  classical
  induction L using Finset.induction_on with
  | empty => rw [sum_empty];exact zero h
  | @insert i L v ih =>
    rw [sum_insert v]
    exact (p _ (mem_insert_self i _)).add (ih (fun _ a => p _ (mem_insert_of_mem a)))

lemma scale (a : Generator s A) (h : 0 ≤ t) : Generator s (t • A) := by
  obtain ⟨F,i,f,p⟩ := a
  refine ⟨fun u => F (u*t),by simp [i],?_,fun u r => p _ (mul_nonneg r h)⟩
  have v := (show HasDerivAt F A ((0:ℝ)*t) by rwa [zero_mul]).scomp (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).mul_const t)
  simpa only [Function.comp_def,one_mul] using v

lemma exponential (a : Generator s A) : Network s (NormedSpace.exp A) := by
  obtain ⟨F,i,f,p⟩ := a
  exact (Network.isClosed s).mem_of_tendsto (product_limit f i)
    (Eventually.of_forall fun n => (p (1/n) (by positivity)).pow n)

lemma edge (g : Signs s) (h : x ≠ y) :
    Generator s (((s x.val*s y.val:ℝ):ℂ) • dot x y) := by
  rw [← bridge_id]
  let F := fun t : ℝ => (exp (-t):ℂ) • ((1:Op (Bits Λ)) + ((2*t:ℝ):ℂ) • bridge s x y)
  refine ⟨F,by simp [F],?_,fun t ht =>
    (exchange_step g h (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht)).scale (exp_pos _).ne'⟩
  have w := (hasDerivAt_id' (0:ℝ)).neg.exp.smul
    ((((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const
      (bridge s x y)).const_add 1)
  simp only [Pi.neg_apply,one_mul,neg_zero,exp_zero,one_smul,mul_one,mul_zero,zero_smul,add_zero,neg_smul] at w
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.coe_smul]
  simpa only [F,Complex.coe_smul,sub_eq_add_neg] using w

end Generator
end Magnets.Lee
