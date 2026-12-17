import Magnets.Four.Invariant

/-! # Real normalized traces and Rayleigh with an arbitrary denominator -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y i j : Λ} {A B C D U V X Y : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

def av {κ : Type} [Fintype κ] (Z : ℝ) (X : Op κ) := value X / Z
section
variable {κ : Type} [Fintype κ] (Z : ℝ) (M N L : Op κ)
lemma av_cycle : av Z (M*N) = av Z (N*M) := by rw [av,av,value,value,trace_mul_comm]
lemma av_add : av Z (M+N) = av Z M + av Z N := by simp [av,value,add_div]
lemma av_sub : av Z (M-N) = av Z M - av Z N := by simp [av,value,sub_div]
lemma av_neg : av Z (-M) = -av Z M := by simp [av,value,neg_div]
lemma av_smul (t : ℝ) : av Z ((t:ℂ) • M) = t*av Z M := by
  rw [av,value,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,mul_div_assoc,av,value]
lemma av_two : av Z ((2:ℂ) • M) = 2*av Z M := by simpa using av_smul Z M 2
lemma av_sum {α : Type} (S : Finset α) (f : α → Op κ) :
    av Z (∑ i ∈ S, f i) = ∑ i ∈ S, av Z (f i) := by
  simp only [av,value,trace_sum,Complex.re_sum,Finset.sum_div]
lemma av_zero : av Z (0:Op κ) = 0 := by simp [av,value]
lemma av_action : av Z (action M N) = 0 := by simp [av,value,action_trace]
end

lemma rayleigh_av (Z : ℝ) (a : Network s A) (b : Network s B) (x y : Λ) (p q : Direction) :
    av Z (A*B) * av Z (A*insert s x p*B*insert s y q) ≤
      av Z (A*insert s x p*B) * av Z (A*B*insert s y q) := by
  simp only [av,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (rayleigh a b x y p q) (mul_self_nonneg _)

end Magnets.Lee
