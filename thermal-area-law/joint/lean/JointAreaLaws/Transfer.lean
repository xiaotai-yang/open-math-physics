import JointAreaLaws.Volume
import Mathlib.Algebra.BigOperators.Fin

/-!
Transfer matrices for a chain of k slabs and k+1 bonds. The bound depends
on the squared weights of each bond once, irrespective of its dimension.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Matrix Real Finset
variable {α n : Type} [Fintype α] [Fintype n] {k : ℕ}

def chain : {k : ℕ} → (Fin k → Op α) → Matrix α n ℂ → Matrix α n ℂ
  | 0, _, R => R
  | k+1, T, R => T 0 * chain (k := k) (fun j => T j.succ) R

def transfer (L : Matrix n α ℂ) (T : Fin k → Op α) (R : Matrix α n ℂ) := L * chain T R

omit [Fintype n] in
theorem transfer_apply (L : Matrix n α ℂ) (T : Fin k → Op α) (R : Matrix α n ℂ)
    (i j : n) :
    transfer L T R i j =
      ∑ s : Fin (k+1) → α, L i (s 0) *
        (∏ r : Fin k, T r (s r.castSucc) (s r.succ)) * R (s (Fin.last k)) j := by
  induction k generalizing L with
  | zero =>
    rw [← (Fin.consEquiv (fun _ : Fin 1 => α)).sum_comp, Fintype.sum_prod_type]
    simp [transfer, chain, Matrix.mul_apply, Fin.consEquiv_apply, show Fin.last 0 = 0 from rfl]
  | succ k ih =>
    let V := fun i : Fin k => T i.succ
    have e : transfer L T R = transfer (L * T 0) V R := by
      rw [transfer,chain,← Matrix.mul_assoc]; rfl
    rw [e, ih _ V, ← (Fin.consEquiv (fun _ : Fin (k+2) => α)).sum_comp,
      Fintype.sum_prod_type, sum_comm (s := univ) (t := univ) (f :=
        fun a s => L i ((Fin.consEquiv (fun _ : Fin (k+2) => α)) (a,s) 0) *
          (∏ r : Fin (k+1), T r ((Fin.consEquiv (fun _ : Fin (k+2) => α)) (a,s) r.castSucc)
             ((Fin.consEquiv (fun _ : Fin (k+2) => α)) (a,s) r.succ)) *
          R ((Fin.consEquiv (fun _ : Fin (k+2) => α)) (a,s) (Fin.last (k+1))) j)]
    refine sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul,Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_succ (n := k)]
    simp only [V,Fin.consEquiv_apply,Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_zero,
      Fin.cons_succ,← Fin.succ_last,mul_assoc]

variable [DecidableEq α] [DecidableEq n] [Nonempty n]

theorem volume_chain (T : Fin k → Op α) (R : Matrix α n ℂ) :
    volume (chain T R) ≤
      ((∏ i, matHsNorm (T i)) / √(Fintype.card n:ℝ)^k *
        (matHsNorm R / √(Fintype.card n:ℝ))) ^ Fintype.card n := by
  induction k with
  | zero => simpa [chain] using volume_bound R
  | succ k ih =>
    rw [chain]
    apply (volume_mul _ _).trans
    have h := matHsNorm_nonneg (T 0)
    refine (mul_le_mul_of_nonneg_left (ih (fun i => T i.succ)) (by positivity :
      0 ≤ (matHsNorm (T 0) / √(Fintype.card n:ℝ)) ^ Fintype.card n)).trans_eq ?_
    rw [← mul_pow,Fin.prod_univ_succ,pow_succ]
    congr 1
    ring

theorem transfer_det (L : Matrix n α ℂ) (T : Fin k → Op α) (R : Matrix α n ℂ) :
    ‖(transfer L T R).det‖ ≤
      ((matHsNorm L / √(Fintype.card n:ℝ)) * (∏ i, matHsNorm (T i)) *
        (matHsNorm R / √(Fintype.card n:ℝ)) / √(Fintype.card n:ℝ)^k) ^ Fintype.card n := by
  rw [← volume_square,transfer]
  apply (volume_mul L _).trans
  have h := matHsNorm_nonneg L
  refine (mul_le_mul_of_nonneg_left (volume_chain T R) (by positivity :
    0 ≤ (matHsNorm L / √(Fintype.card n:ℝ)) ^ Fintype.card n)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

omit [DecidableEq α] [DecidableEq n] [Nonempty n] in
theorem hs_factor_bound (M : Matrix n α ℂ) (a : n → ℝ) (b : α → ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ a i * b j) :
    matHsNorm M ≤ √(∑ i, a i ^ 2) * √(∑ j, b j ^ 2) := by
  rw [matHsNorm,matHsNormSq_eq_sum,← sqrt_mul (by positivity),Finset.sum_mul_sum]
  apply sqrt_le_sqrt
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i j) 2

theorem join_weights (a : Fin (k+1) → ℝ) :
    a 0 * (∏ i : Fin k, a i.castSucc * a i.succ) * a (Fin.last k) =
      ∏ i, a i ^ 2 := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow, sq]
  conv_rhs =>
    lhs; rw [Fin.prod_univ_succ]
  conv_rhs =>
    rhs; rw [Fin.prod_univ_castSucc]
  ring

omit [DecidableEq α] [DecidableEq n] in
theorem end_bound (M : Matrix n α ℂ) (A : ℝ) (ha : 0 ≤ A) (w : α → ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ A * w j) :
    matHsNorm M / √(Fintype.card n:ℝ) ≤ A * √(∑ j, w j^2) := by
  rw [div_le_iff₀ (by positivity)]
  apply (hs_factor_bound M (fun _ => A) w h).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,sqrt_mul (by positivity),sqrt_sq ha]
  ring

theorem weighted_transfer (L : Matrix n α ℂ) (T : Fin k → Op α) (R : Matrix α n ℂ)
    (w : Fin (k+1) → α → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : ∀ i s, ‖L i s‖ ≤ A * w 0 s)
    (hr : ∀ s j, ‖R s j‖ ≤ B * w (Fin.last k) s)
    (ht : ∀ i s t, ‖T i s t‖ ≤ w i.castSucc s * w i.succ t) :
    ‖(transfer L T R).det‖ ≤
      (A * B * (∏ i, ∑ s, w i s ^ 2) / √(Fintype.card n:ℝ)^k) ^ Fintype.card n := by
  let a := fun i => √(∑ s, w i s^2)
  have h₁ := end_bound L A ha _ hl
  have h₂ := end_bound Rᴴ B hb (w (Fin.last k)) (fun i s => by
    rw [conjTranspose_apply,norm_star]; exact hr _ _)
  rw [matHsNorm_conjTranspose] at h₂
  have hm : ∏ i, matHsNorm (T i) ≤ ∏ i : Fin k, a i.castSucc * a i.succ :=
    prod_le_prod (fun _ _ => matHsNorm_nonneg _) fun i _ =>
      hs_factor_bound _ _ _ (ht i)
  have hx : 0 ≤ ∏ i, matHsNorm (T i) := prod_nonneg (fun _ _ => matHsNorm_nonneg _)
  have h₃ := matHsNorm_nonneg L
  have h₄ := matHsNorm_nonneg R
  have h₅ := mul_le_mul h₁ hm hx (by positivity)
  have h₆ := mul_le_mul h₅ h₂ (by positivity) (mul_nonneg (by positivity) (hx.trans hm))
  apply (transfer_det L T R).trans
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply h₆.trans_eq
  calc
    _ = A*B*(a 0 * (∏ i : Fin k, a i.castSucc * a i.succ) * a (Fin.last k)) := by
      unfold a; ring
    _ = _ := by
      rw [join_weights]
      congr 1
      exact prod_congr rfl fun i _ => Real.sq_sqrt (by positivity)

end JointAreaLaws
