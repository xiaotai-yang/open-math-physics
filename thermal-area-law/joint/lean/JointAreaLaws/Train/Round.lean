import JointAreaLaws.Train.Perturb

/-! Dyadic output. Shrinking each slice before rounding leaves exactly the norm allowance needed for an unchanged contraction bound. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Bits Lower
variable {d D : ℕ} {Λ : Box 1 d} {T : Core Λ D}

def scalar (p : ℕ) (x : ℝ) : ℚ := (⌊x*2^p⌋ : ℚ)/2^p
def rounded (p : ℕ) (z : ℂ) : Gaussian := (scalar p z.re,scalar p z.im)

theorem scalar_error (p : ℕ) (x : ℝ) : |(scalar p x:ℝ)-x| ≤ 1/2^p := by
  unfold scalar
  push_cast
  have he := Int.floor_le (x*2^p)
  have hu := Int.lt_floor_add_one (x*2^p)
  rw [mul_comm x] at he hu ⊢
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem rounded_error (p : ℕ) (z : ℂ) : ‖value (rounded p z)-z‖ ≤ 2/2^p := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp [value,rounded]
  exact (add_le_add (scalar_error _ _) (scalar_error _ _)).trans_eq (by ring)

def output (p : ℕ) (T : Core Λ D) : Core Λ D :=
  fun i a b => Matrix.of fun j k => value (rounded p (T i a b j k))

def loss (d D p : ℕ) := (d:ℝ)*D*(2/2^p)

theorem round_loss (T : Core Λ D) (p : ℕ) :
    Amplifies (output p T - T) (loss d D p) := entries fun _ _ _ _ _ => rounded_error _ _

def attenuate (p : ℕ) (T : Core Λ D) := ((1-loss d D p:ℝ):ℂ) • T

theorem loss_nn (d D p : ℕ) : 0 ≤ loss d D p := by unfold loss;positivity

theorem rounded_stable (ht : Stable T) {p : ℕ} (hp : loss d D p ≤ 1) :
    Stable (output p (attenuate p T)) := by
  have h₁ := (stable_iff.mp ht).scale zero_le_one ((1-loss d D p:ℝ):ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hp),mul_one] at h₁
  change Amplifies (attenuate p T) (1-loss d D p) at h₁
  have h₂ := (round_loss (attenuate p T) p).add h₁ (loss_nn _ _ _) (sub_nonneg.mpr hp)
  rw [sub_add_cancel,add_sub_cancel] at h₂
  exact stable_iff.mpr h₂

theorem rounded_difference (ht : Stable T) (p : ℕ) :
    Amplifies (output p (attenuate p T) - T) (2*loss d D p) := by
  have he : attenuate p T - T = ((-loss d D p:ℝ):ℂ) • T := by
    rw [attenuate,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,
      Complex.ofReal_neg,neg_smul];abel
  have h₁ := (stable_iff.mp ht).scale zero_le_one ((-loss d D p:ℝ):ℂ)
  rw [Complex.norm_real,norm_neg,Real.norm_of_nonneg (loss_nn _ _ _),mul_one,← he] at h₁
  have h₂ := (round_loss (attenuate p T) p).add h₁ (loss_nn _ _ _) (loss_nn _ _ _)
  rw [sub_add_sub_cancel,← two_mul] at h₂
  exact h₂

theorem stable_entry (ht : Stable T) (i : Fin Λ.length) (a b : Symbol Λ i) (j k : Fin D) :
    ‖T i a b j k‖ ≤ 1 := by
  let v : Fin D → ℂ := Pi.single k (1:ℂ)
  let f (a b) := mass (T i a b *ᵥ v)
  have ha (a b) : 0 ≤ f a b := by unfold f mass;positivity
  have hm : mass v = 1 := by simp [mass,v,Pi.single_apply,apply_ite norm]
  have he : f a b ≤ 1 := by
    refine le_trans (single_le_sum (s := univ) (f := f a) (fun t _ => ha _ t) (mem_univ b)) ?_
    refine le_trans (single_le_sum (s := univ) (f := fun x => ∑ y,f x y)
      (fun _ _ => sum_nonneg fun _ _ => ha _ _) (mem_univ a)) ?_
    exact (ht i v).trans_eq hm
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  apply le_trans _ he
  have h := single_le_sum (s := univ) (f := fun t => ‖(T i a b *ᵥ v) t‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
  simpa [v,mulVec,dotProduct,Pi.single_apply,f,mass] using h

def grid {d : ℕ} {Λ : Box 1 d} (p : ℕ) (T : Train Λ) :=
  ∀ i a b j k,∃ z : ℂ, ‖z‖ ≤ 1 ∧ T.tensor i a b j k = rounded p z

def asTrain {D : ℕ} (p : ℕ) (T : Core Λ (D+1)) : Train Λ where
  width := D
  tensor i a b j k := rounded p (attenuate p T i a b j k)

theorem asTrain_eq {D : ℕ} (p : ℕ) (T : Core Λ (D+1)) :
    (asTrain p T).amplitude = eval (output p (attenuate p T)) := rfl

theorem asTrain_grid {D : ℕ} {T : Core Λ (D+1)} (ht : Stable T) {p : ℕ}
    (hp : loss d (D+1) p ≤ 1) : grid p (asTrain p T) := by
  intro i a b j k
  refine ⟨attenuate p T i a b j k,?_,rfl⟩
  rw [attenuate]
  change ‖((1-loss d (D+1) p:ℝ):ℂ) • T i a b j k‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hp)]
  exact mul_le_one₀ (sub_le_self _ (loss_nn _ _ _)) (norm_nonneg _) (stable_entry ht _ _ _ _ _)

open scoped Matrix.Norms.Frobenius in
theorem hs_rev {I : Type} [Fintype I] [DecidableEq I] (M N : Op I) :
    matHsNorm (M-N) = matHsNorm (N-M) := by rw [hs_frobenius,hs_frobenius,norm_sub_rev]

theorem finite_train {M : Op Λ.Config} (hm : matHsNorm M ≤ 1) {δ : ℝ}
    (h : Accessible Λ M D δ) (hD : 1 ≤ D) (hδ : 0 ≤ δ) {p : ℕ}
    (hp : loss d D p ≤ 1) :
    ∃ T : Train Λ,T.bond = D ∧ grid p T ∧
      matHsNorm (T.amplitude-M) ≤ Λ.length*(δ+2*loss d D p) := by
  cases D with
  | zero => omega
  | succ D =>
    obtain ⟨U,hU,he⟩ := one_train h hδ hm
    refine ⟨asTrain p U,rfl,asTrain_grid hU hp,?_⟩
    have hg := perturb (rounded_stable hU hp) hU (rounded_difference hU p)
      (mul_nonneg (by norm_num) (loss_nn _ _ _))
    rw [asTrain_eq,show eval (output p (attenuate p U))-M =
      (eval (output p (attenuate p U))-eval U) + (eval U-M) from (sub_add_sub_cancel _ _ _).symm]
    have hh : matHsNorm (eval U-M) ≤ Λ.length*δ := by
      rw [hs_rev];exact he
    exact (hs_triangle _ _).trans ((add_le_add hg hh).trans_eq (by ring))


end JointAreaLaws.Trains
