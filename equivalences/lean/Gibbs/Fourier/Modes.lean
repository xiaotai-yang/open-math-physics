import Gibbs.Hamiltonian.Evolution
import Gibbs.Quantum.Columns

/-!
# Finite lists of modes

Different systems can have unrelated spectra and degeneracies. Their
difference is represented by concatenating two lists with opposite signs.
No sorting or separation of the frequencies is required.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG

structure Modes (ι : Type*) where
  label : Type
  finite : Fintype label
  ν : label → ℝ
  part : label → Op ι

attribute [instance] Modes.finite

namespace Modes
variable {ι κ : Type*}

def signal (X : Modes ι) (t : ℝ) : Op ι := ∑ i, phase (X.ν i) t • X.part i

def minus (X Y : Modes ι) : Modes ι :=
  ⟨X.label ⊕ Y.label, inferInstance, Sum.elim X.ν Y.ν, Sum.elim X.part (fun j => -Y.part j)⟩

def shifted (X : Modes ι) (s t : ℝ) : Modes ι :=
  ⟨X.label, X.finite, fun i => X.ν i + s, fun i => phase (X.ν i) t • X.part i⟩

lemma sum_minus {M : Type*} [AddCommMonoid M] (X Y : Modes ι)
    (f : (X.minus Y).label → M) :
    ∑ i, f i = (∑ i : X.label, f (Sum.inl i)) + ∑ j : Y.label, f (Sum.inr j) :=
  Fintype.sum_sum_type f

lemma signal_minus (X Y : Modes ι) (t : ℝ) :
    (X.minus Y).signal t = X.signal t - Y.signal t := by
  unfold signal
  rw [sum_minus]
  simp only [minus, Sum.elim_inl, Sum.elim_inr, smul_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg]

lemma signal_shifted (X : Modes ι) (s t u : ℝ) :
    (X.shifted s t).signal u = phase s u • X.signal (u+t) := by
  simp only [signal, shifted, Finset.smul_sum, smul_smul]
  refine sum_congr rfl fun i _ => ?_
  have e : phase (X.ν i + s) u = phase s u * phase (X.ν i) u := by
    rw [phase, phase, phase, ← Complex.exp_add, Complex.ofReal_add]
    congr 1
    ring
  rw [e, phase_add, mul_assoc]

lemma shifted_norm (X : Modes ι) [Fintype ι] [DecidableEq ι] (s t u : ℝ) :
    ‖(X.shifted s t).signal u‖ = ‖X.signal (u+t)‖ := by
  rw [signal_shifted, norm_smul, phase_norm, one_mul]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def embed (X : Modes ι) (f : Op ι →⋆ₐ[ℂ] Op κ) : Modes κ :=
  ⟨X.label, X.finite, X.ν, fun i => f (X.part i)⟩

lemma signal_embed (X : Modes ι) (f : Op ι →⋆ₐ[ℂ] Op κ) (t : ℝ) :
    (X.embed f).signal t = f (X.signal t) := by
  simp only [signal, embed, map_sum, map_smul]
  rfl

def pair (k : ℝ → ℝ → ℝ) (X Y : Modes ι) (A : Op ι) : Op ι :=
  ∑ i, ∑ j, (k (X.ν i) (Y.ν j) : ℂ) • ((X.part i)ᴴ * A * Y.part j)

omit [DecidableEq ι] in
lemma pair_minus_left (k : ℝ → ℝ → ℝ) (X Y Z : Modes ι) (A : Op ι) :
    pair k (X.minus Y) Z A = pair k X Z A - pair k Y Z A := by
  unfold pair
  simp_rw [sum_minus]
  simp only [minus, Sum.elim_inl, Sum.elim_inr,
    conjTranspose_neg, neg_mul, smul_neg, sum_neg_distrib, sub_eq_add_neg]

omit [DecidableEq ι] in
lemma pair_minus_right (k : ℝ → ℝ → ℝ) (X Y Z : Modes ι) (A : Op ι) :
    pair k X (Y.minus Z) A = pair k X Y A - pair k X Z A := by
  unfold pair
  simp_rw [sum_minus]
  simp only [minus, Sum.elim_inl, Sum.elim_inr,
    mul_neg, smul_neg, sum_neg_distrib, sub_eq_add_neg, sum_add_distrib]

omit [DecidableEq ι] in
lemma pair_diff (k : ℝ → ℝ → ℝ) (X Y U V : Modes ι) (A : Op ι) :
    pair k X Y A - pair k U V A =
      pair k (X.minus U) Y A + pair k U (Y.minus V) A := by
  rw [pair_minus_left, pair_minus_right]
  abel

lemma pair_embed (k : ℝ → ℝ → ℝ) (X Y : Modes ι) (f : Op ι →⋆ₐ[ℂ] Op κ) (A : Op ι) :
    pair k (X.embed f) (Y.embed f) (f A) = f (pair k X Y A) := by
  simp only [pair, embed, map_sum, map_smul, map_mul, embed_star]
  rfl

omit [DecidableEq ι] in
lemma pair_sub (k l : ℝ → ℝ → ℝ) (X Y : Modes ι) (A : Op ι) :
    pair (fun x y => k x y - l x y) X Y A = pair k X Y A - pair l X Y A := by
  simp only [pair, Complex.ofReal_sub, sub_smul, sum_sub_distrib]

end Modes
end Gibbs.CKG
