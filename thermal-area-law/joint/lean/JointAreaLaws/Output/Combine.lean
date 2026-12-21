import JointAreaLaws.Output.Regimes
import JointAreaLaws.Code.Gaussian

/-! Recombining a fixed number of product experiments. Each scalar is obtained by a uniform program, and the output error is additive. -/
noncomputable section
namespace JointAreaLaws.Output
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Engine Segment Channel
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I A : Type} {C : Context I} {T : Tape I} {x y : I → Gaussian}

namespace Local
theorem constant (ht : Supply C T) (x : Gaussian) : Local C T (fun _ => x) :=
  ⟨ht.read (Calc.const _ _),Size.const _ _⟩
theorem add (h : Local C T x) (g : Local C T y) (ht : Supply C T) :
    Local C T (fun i => x i+y i) :=
  (h.pair g).apply ht fun _ _ _ _ hv => hv.fst.gadd hv.snd
theorem times (h : Local C T x) (g : Local C T y) (ht : Supply C T) :
    Local C T (fun i => Code.Gaussian.times (x i) (y i)) :=
  (h.pair g).apply ht fun _ _ _ _ hv => hv.fst.gtimes hv.snd

theorem sum (ht : Supply C T) {F : I → A → Gaussian} (s : Finset A)
    (h : ∀ j,Local C T (fun i => F i j)) : Local C T fun i => ∑ j ∈ s,F i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact constant ht _
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j).add ih ht
end Local

def Computes (C : Context I) (T : Tape I) (f : I → ℂ) (ε : I → ℝ) :=
  ∃ z : I → Gaussian,Local C T z ∧ ∀ i,‖value (z i)-f i‖ ≤ ε i

variable {f : I → ℂ} {ε : I → ℝ}

theorem Computes.congr {g : I → ℂ} (h : Computes C T f ε) (he : ∀ i,f i = g i) :
    Computes C T g ε := by rwa [← funext he]

theorem Computes.sum [Fintype A] (ht : Supply C T)
    (c : I → A → Gaussian) (F : I → A → ℂ)
    (hc : ∀ a,Local C T fun i => c i a) (hb : ∀ i a,‖value (c i a)‖ ≤ 1)
    (h : ∀ a,Computes C T (fun i => F i a) ε) :
    Computes C T (fun i => ∑ a,value (c i a)*F i a) (fun i => Fintype.card A * ε i) := by
  unfold Computes at h
  choose v hv he using h
  let y i a := Code.Gaussian.times (c i a) (v a i)
  refine ⟨fun i => ∑ a,y i a,Local.sum (F := y) ht univ (fun a => (hc a).times (hv a) ht),?_⟩
  intro i
  rw [Code.Gaussian.sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (g := fun _ => ε i) ?_).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])
  intro a _
  unfold y
  rw [Code.Gaussian.value_times,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb i a)).trans (he a i)

variable {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    {E : ∀ i,Energy (X i)} {z r : I → ℂ} {V W R S : ∀ i,Op (X i)}

section
variable {X : Type} [Fintype X] [DecidableEq X]
    (E : Energy X) (z r : ℂ) (V W R S : Op X) [Fintype A] (c : A → Gaussian) (P : A → Op X)

def expand := ∑ a,value (c a) • P a

variable [Nonempty X]

theorem sum₁ : Rates.target E z r (expand c P) W R S =
    ∑ a,value (c a)*Rates.target E z r (P a) W R S := by
  simp only [Rates.target,Rates.side,expand,Matrix.sum_mul,Matrix.smul_mul,trace_sum,
    trace_smul,smul_eq_mul]
theorem sum₂ : Rates.target E z r V (expand c P) R S =
    ∑ a,value (c a)*Rates.target E z r V (P a) R S := by
  simp only [Rates.target,Rates.side,Rates.exactWord,expand,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]
theorem sum₃ : Rates.target E z r V W (expand c P) S =
    ∑ a,value (c a)*Rates.target E z r V W (P a) S := by
  simp only [Rates.target,Rates.side,expand,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_sum,
    Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]
theorem sum₄ : Rates.target E z r V W R (expand c P) =
    ∑ a,value (c a)*Rates.target E z r V W R (P a) := by
  simp only [Rates.target,Rates.side,Rates.exactWord,expand,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]
end


end JointAreaLaws.Output
