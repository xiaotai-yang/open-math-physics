import JointAreaLaws.Train.Waves

/-! A stack of normalized site tensors admits a sitewise error estimate with linear dependence on the length. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Lower
variable {d D : ℕ} {Λ : Box 1 d} {T Y : Core Λ D} {r s : ℝ}

def Amplifies (T : Core Λ D) (r : ℝ) := ∀ (i : Fin Λ.length) (v : Fin D → ℂ),
  (∑ a,∑ b,mass (T i a b *ᵥ v)) ≤ r^2 * mass v

def combine (T : Core Λ D) (i : Fin Λ.length) (v : Fin D → ℂ) :
    (Symbol Λ i × Symbol Λ i × Fin D) → ℂ :=
  fun p => (T i p.1 p.2.1 *ᵥ v) p.2.2

theorem amplifies_iff (hr : 0 ≤ r) : Amplifies T r ↔
    ∀ i v,len (combine T i v) ≤ r*len v := by
  have he (i v) : len (combine T i v)^2 = ∑ a,∑ b,mass (T i a b *ᵥ v) := by
    rw [len_sq,mass,Fintype.sum_prod_type];simp_rw [Fintype.sum_prod_type];rfl
  unfold Amplifies
  exact forall_congr' fun i => forall_congr' fun v => by
    rw [← sq_le_sq₀ (Wire.len_nn _) (mul_nonneg hr (Wire.len_nn _)),he,mul_pow,len_sq]

theorem stable_iff : Stable T ↔ Amplifies T 1 := by simp only [Stable,Amplifies,one_pow,one_mul]

theorem Amplifies.add (h : Amplifies T r) (k : Amplifies Y s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Amplifies (T+Y) (r+s) := by
  refine (amplifies_iff (add_nonneg hr hs)).mpr fun i v => ?_
  have he : combine (T+Y) i v = combine T i v + combine Y i v := by
    ext p;simp [combine,add_mulVec]
  rw [he,add_mul]
  exact (len_add _ _).trans (add_le_add ((amplifies_iff hr).mp h _ _) ((amplifies_iff hs).mp k _ _))

theorem Amplifies.scale (h : Amplifies T r) (hr : 0 ≤ r) (z : ℂ) :
    Amplifies (z • T) (‖z‖*r) := by
  refine (amplifies_iff (mul_nonneg (norm_nonneg _) hr)).mpr fun i v => ?_
  have he : combine (z • T) i v = z • combine T i v := by
    ext p;simp [combine,smul_mulVec]
  rw [he,Wire.len_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((amplifies_iff hr).mp h _ _) (norm_nonneg _)

theorem Amplifies.mono (h : Amplifies T r) (hr : 0 ≤ r) (h' : r ≤ s) : Amplifies T s :=
  (amplifies_iff (hr.trans h')).mpr fun i v => ((amplifies_iff hr).mp h i v).trans
    (mul_le_mul_of_nonneg_right h' (Wire.len_nn _))

theorem entry_mass (A : Op (Fin D)) (h : ∀ i j,‖A i j‖ ≤ r) (v : Fin D → ℂ) :
    mass (A *ᵥ v) ≤ (D:ℝ)^2 * r^2 * mass v := by
  have he (i) : ‖(A *ᵥ v) i‖^2 ≤ (D:ℝ)*r^2*mass v := by
    have h₁ := Wire.pair_cauchy (star (A i)) v
    rw [Wire.pair,star_star] at h₁
    apply (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
    rw [mul_pow,len_sq,len_sq]
    apply mul_le_mul_of_nonneg_right _ (by unfold mass;positivity)
    refine (sum_le_sum (g := fun _ => r^2) fun j _ => ?_).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
    rw [Pi.star_apply,norm_star]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i j) _
  exact (sum_le_sum (s := univ) (fun i _ => he i)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring)

theorem entries (h : ∀ i a b j k,‖T i a b j k‖ ≤ r) :
    Amplifies T (d*D*r) := by
  intro i v
  let N := Λ.spin (Λ.site i) + 1
  have he : (N:ℝ) ≤ d := by exact_mod_cast Λ.bound (Λ.site i)
  have hl := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => entry_mass _ (h i a b) v
  simp only [sum_const,card_univ,Symbol,Fintype.card_fin,nsmul_eq_mul] at hl
  refine hl.trans ?_
  have hm : 0 ≤ mass v := by unfold mass;positivity
  calc
    _ = ((N:ℝ)*D*r)^2 * mass v := by unfold N;ring
    _ ≤ _ := by rw [mul_pow,mul_pow,mul_pow,mul_pow];gcongr

variable [NeZero D]

theorem tail_gap (ht : Stable T) (hy : Stable Y) (h : Amplifies (T-Y) r) (hr : 0 ≤ r)
    (i : ℕ) (hi : i ≤ Λ.length) :
    size (tailVec T i - tailVec Y i) ≤ ((Λ.length:ℝ) - i)*r := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have he : tailVec T Λ.length = tailVec Y Λ.length := by funext p j;simp [tailVec,suffix_stop]
    rw [he,sub_self,sub_self,zero_mul]
    exact (show size (0:Wave Λ Λ.length D) = 0 by simp [size,len];rfl).le
  | of_succ i hi ih =>
    let j : Fin Λ.length := ⟨i,hi⟩
    let v := tailVec T (i+1)
    let w := tailVec Y (i+1)
    have he : tailVec T i - tailVec Y i =
        move j (T j) (v-w) + move j ((T-Y) j) w := by
      change tailVec T j.val - tailVec Y j.val = _
      rw [tail_rec,tail_rec]
      funext a
      simp only [move,Pi.sub_apply,Pi.add_apply,mulVec_sub,sub_mulVec]
      unfold v w;dsimp only [j];abel
    rw [he]
    have ha := (move_size j (T j) (v-w) zero_le_one ((stable_iff.mp ht) j)).trans
      (by rw [one_mul];exact ih : 1*size (v-w) ≤ ((Λ.length:ℝ)-(i+1:ℕ))*r)
    have hb := (move_size j ((T-Y) j) w hr (h j)).trans
      (mul_le_of_le_one_right hr (tail_norm hy _ hi))
    apply (size_add _ _).trans
    apply (add_le_add ha hb).trans_eq
    push_cast;ring

def all (Λ : Box 1 d) : Λ.Config ≃ Tail Λ 0 where
  toFun x := ⟨x,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem perturb (ht : Stable T) (hy : Stable Y) (h : Amplifies (T-Y) r) (hr : 0 ≤ r) :
    matHsNorm (eval T-eval Y) ≤ Λ.length*r := by
  have hg := tail_gap ht hy h hr 0 (Nat.zero_le _)
  rw [Nat.cast_zero,sub_zero] at hg
  apply le_trans _ hg
  apply le_of_sq_le_sq _ (size_nn _)
  rw [matHsNorm_sq,matHsNormSq_eq_sum,← Fintype.sum_prod_type (fun p : Λ.Config × Λ.Config => ‖(eval T-eval Y) p.1 p.2‖^2),size_sq,
    ← (Equiv.prodCongr (all Λ) (all Λ)).sum_comp]
  apply sum_le_sum
  intro p _
  exact single_le_sum (f := fun j => ‖(tailVec T 0 - tailVec Y 0) ((all Λ) p.1,(all Λ) p.2) j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ 0)


end JointAreaLaws.Trains
