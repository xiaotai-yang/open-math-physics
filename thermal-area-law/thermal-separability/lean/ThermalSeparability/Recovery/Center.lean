import ThermalSeparability.Recovery.Bilateral

/-!
# A bound using only the information outside the center

The memory on the left is L × E and that on the right is T × F.
The emitters act on L and T only. E × F is untouched, and therefore
its possibly large mutual information is a lower bound at every step.
-/
noncomputable section
namespace ThermalSeparability.Recovery
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Receivers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B U V E F : Type}
  [Fintype A] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V]
  [DecidableEq E] [DecidableEq F]

def pass (E : Type) [DecidableEq E] (L : Matrix (U × A) A ℂ) :
    Matrix (U × A × E) (A × E) ℂ :=
  (L ⊗ₖ (1:Op E)).submatrix (Equiv.prodAssoc U A E).symm id

omit [DecidableEq U] in
theorem pass_iso {L : Matrix (U × A) A ℂ} (h : Lᴴ*L = 1) (E : Type)
    [Fintype E] [DecidableEq E] :
    (pass E L)ᴴ * pass E L = 1 := by
  rw [pass,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id,
    conjTranspose_kronecker,conjTranspose_one,←mul_kronecker_mul,h,one_mul,one_kronecker_one]

theorem pass_test {L : Matrix (U × A) A ℂ} (h : Lᴴ*L = 1) (X : Op E) :
    (pass E L)ᴴ * sndOp U _ (sndOp A E X) * pass E L = sndOp A E X := by
  let e := (Equiv.prodAssoc U A E).symm
  have he : sndOp U _ (sndOp A E X) = (sndOp (U × A) E X).submatrix e e := by
    ext ⟨u,⟨a,i⟩⟩ ⟨v,⟨b,j⟩⟩ : 1
    simp [snd_eq,kroneckerMap_apply,Matrix.one_apply,e]
    split_ifs <;> simp_all
  rw [he,pass,conjTranspose_submatrix, submatrix_mul_equiv,submatrix_mul_equiv,
    submatrix_id_id,conjTranspose_kronecker,conjTranspose_one,snd_eq,snd_eq,
    ← mul_kronecker_mul,←mul_kronecker_mul,Matrix.mul_one,h,one_mul,mul_one]

def middle (ρ : State ((A × E) × (B × F))) := right (regroup ρ)

namespace Emitters
variable (P : Emitters A B U V)

def withCenter (E F : Type) [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] :
    Emitters (A × E) (B × F) U V :=
  ⟨pass E P.L,pass F P.R,pass_iso P.left E,pass_iso P.right F⟩

theorem center (ρ : State ((A × E) × (B × F))) :
    (middle ((P.withCenter E F).next ρ)).mat = (middle ρ).mat := by
  apply mean_product_equality
  intro X Y
  rw [middle,middle,memory_test,memory_test]
  unfold next apply
  rw [memory_test,via_pair_mean _ (P.withCenter E F).left (P.withCenter E F).right]
  change ρ.mean (((pass E P.L)ᴴ * sndOp _ _ (sndOp _ _ X) * pass _ _) ⊗ₖ
    ((pass F P.R)ᴴ * sndOp _ _ (sndOp _ _ Y) * pass _ _)) = _
  rw [pass_test P.left,pass_test P.right]

theorem floor (ρ : State ((A × E) × (B × F))) (n : ℕ) :
    mutualInfo (middle ρ) ≤ mutualInfo ((P.withCenter E F).next^[n] ρ) := by
  have he : (middle ((P.withCenter E F).next^[n] ρ)).mat = (middle ρ).mat := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',center,ih]
  exact (mi_congr he).symm.trans_le (memory_info _)

theorem drop_index (ρ : State (A × B)) {H : ℝ} (n : ℕ) (hn : 0 < n)
    (hh : mutualInfo ρ - mutualInfo (P.next^[n] ρ) ≤ H) :
    ∃ j : ℕ, j < n ∧ Transfer.delta (P.apply (P.next^[j] ρ)) ≤ H/n := by
  let a := fun k => mutualInfo (P.next^[k] ρ)
  have he : ∑ j ∈ range n, Transfer.delta (P.apply (P.next^[j] ρ)) = a 0 - a n := by
    simp_rw [P.delta_eq]
    have eg := Finset.sum_range_sub' a n
    simp only [a,Function.iterate_succ_apply'] at eg ⊢
    exact eg
  by_contra! hv
  have ht := sum_lt_sum_of_nonempty (s := range n) (f := fun _ => H/n)
    (g := fun j => Transfer.delta (P.apply (P.next^[j] ρ))) (nonempty_range_iff.mpr hn.ne')
    (fun j hj => hv j (mem_range.mp hj))
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), he] at ht
  exact hh.not_gt ht

theorem pair_test (ρ : State (A × B)) (τ : State (U × V)) {H ε : ℝ} (n : ℕ) (hn : 0 < n)
    (hh : mutualInfo ρ - mutualInfo (P.next^[n] ρ) ≤ H)
    (hm : dist₁ ρ (P.next ρ) ≤ ε) (ho : dist₁ τ (P.out ρ) ≤ ε) :
    PPTApprox τ (n*ε + infoConstant*(H/n)^(1/3:ℝ)) := by
  obtain ⟨j,hj,h⟩ := P.drop_index ρ n hn hh
  let ν := P.next^[j] ρ
  have hv : 0 ≤ Transfer.delta (P.apply ν) := by
    rw [P.delta_eq]; exact sub_nonneg.mpr (P.next_le _)
  have he : dist₁ τ (P.out ν) ≤ n*ε := by
    apply (dist₁.triangle _ (P.out ρ) _).trans
    have hp := (dist₁.nonneg _ _).trans hm
    have hx := (P.output_le ρ ν).trans ((P.iterate_distance ρ j).trans
      (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)))
    have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
    linarith [mul_le_mul_of_nonneg_right hj' hp]
  obtain ⟨σ,hσ,hppt⟩ := estimate_increase (P.apply ν)
  refine ⟨σ,hσ, fun M hM => ?_⟩
  have ht := (dist₁.mean _ _ hM.2.1).trans he
  have hs : evaluation M ((P.out ν).mat - σ.mat) ≤
      infoConstant*(H/n)^(1/3:ℝ) :=
    (hppt M hM).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hv h (by norm_num))
      infoConstant_pos.le)
  change evaluation M (τ.mat-σ.mat) ≤ _
  rw [map_sub,eval_mean,eval_mean] at hs ⊢
  linarith

theorem center_test (ρ : State ((A × E) × (B × F))) (τ : State (U × V)) {H ε : ℝ}
    (n : ℕ) (hn : 0 < n) (hh : mutualInfo ρ - mutualInfo (middle ρ) ≤ H)
    (hm : dist₁ ρ ((P.withCenter E F).next ρ) ≤ ε)
    (ho : dist₁ τ ((P.withCenter E F).out ρ) ≤ ε) :
    PPTApprox τ (n*ε + infoConstant*(H/n)^(1/3:ℝ)) :=
  (P.withCenter E F).pair_test ρ τ n hn
    ((sub_le_sub_left (P.floor ρ n) _).trans hh) hm ho

end Emitters
end ThermalSeparability.Recovery
