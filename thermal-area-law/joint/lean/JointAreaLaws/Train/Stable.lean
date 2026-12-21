import JointAreaLaws.Train.Sweep

/-! The train tensors can be taken contractive when viewed as maps from one bond to the preceding bond and the physical symbols. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Lower
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {d D : ℕ} {Λ : Box 1 d}

theorem mass_contract (A : Matrix I J ℂ) (h : opNorm A ≤ 1) (v : J → ℂ) :
    mass (A *ᵥ v) ≤ mass v := by
  rw [← len_sq,← len_sq]
  exact pow_le_pow_left₀ (Wire.len_nn _) ((opNorm_mulVec_le A (WithLp.toLp 2 v)).trans
    (mul_le_of_le_one_left (Wire.len_nn _) h)) _

theorem IsFrame.norm_star {A : Matrix I (Fin D) ℂ} (h : IsFrame A) : opNorm Aᴴ ≤ 1 := by
  have hh := opNorm_conjTranspose_mul_self Aᴴ
  rw [conjTranspose_conjTranspose] at hh
  nlinarith [h.norm]

theorem IsFrame.small {A : Matrix I (Fin D) ℂ} (h : IsFrame A) : opNorm A ≤ 1 :=
  (opNorm_conjTranspose A).symm.trans_le h.norm_star

omit [DecidableEq I] in
theorem injection_sum (f : I → J) (h : Function.Injective f) (v : J → ℝ) (hv : ∀ j,0 ≤ v j) :
    ∑ i,v (f i) ≤ ∑ j,v j := by
  rw [← sum_image h.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hv _

theorem adjoin_inj {i : Fin Λ.length} {p q : Half Λ i.val} {a b : Symbol Λ i}
    (h : adjoin Λ i p a = adjoin Λ i q b) : p = q ∧ a = b := by
  constructor
  · funext j
    obtain ⟨j,hj⟩ := j
    have hj' : j ∈ Λ.initial (i.val+1) :=
      mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_lt (mem_filter.mp hj).2⟩
    exact (replace_in Λ _ _ ⟨j,hj⟩).symm.trans
      ((congrFun h ⟨_,hj'⟩).trans (replace_in Λ _ _ ⟨j,hj⟩))
  have hv : Λ.site i ∈ Λ.initial (i.val+1) := mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_self _⟩
  have he := congrFun h ⟨_,hv⟩
  simp only [adjoin,take] at he
  rw [replace_out Λ _ _ _ (by rw [site_at]),replace_out Λ _ _ _ (by rw [site_at]),
    Function.update_self,Function.update_self] at he
  exact he

def Stable (T : Core Λ D) := ∀ (i : Fin Λ.length) (v : Fin D → ℂ),
  (∑ a,∑ b,mass (T i a b *ᵥ v)) ≤ mass v

theorem slice_mass (U : Atlas Λ D) (i : Fin Λ.length) (v : Fin D → ℂ) :
    ∑ a,∑ b, mass (nextMatrix U i a b *ᵥ v) ≤ mass (U (i.val+1) *ᵥ v) := by
  let f (u : Symbol Λ i × Symbol Λ i × Pre Λ i.val) :=
    (adjoin Λ i u.2.2.1 u.1,adjoin Λ i u.2.2.2 u.2.1)
  have hf : Function.Injective f := by
    rintro ⟨a,b,p,q⟩ ⟨a',b',p',q'⟩ h
    obtain ⟨rfl,rfl⟩ := adjoin_inj (Prod.mk.inj h).1
    obtain ⟨rfl,rfl⟩ := adjoin_inj (Prod.mk.inj h).2
    rfl
  have he := injection_sum _ hf (fun j => ‖(U (i.val+1) *ᵥ v) j‖^2) (fun _ => sq_nonneg _)
  rw [Fintype.sum_prod_type] at he
  simp_rw [Fintype.sum_prod_type (α₁ := Symbol Λ i) (α₂ := Pre Λ i.val)] at he
  exact he

variable [NeZero D] {M : Op Λ.Config} {δ : ℝ}

theorem final_inj (Λ : Box 1 d) : Function.Injective (finalConfig Λ) :=
  fun _ _ h => (Prod.mk.inj ((Λ.split _).injective h)).1

theorem final_mass (hm : matHsNorm M ≤ 1) (v : Fin D → ℂ) : mass (final M D *ᵥ v) ≤ mass v := by
  let F := finalConfig Λ
  have hf := final_inj Λ
  have hs := injection_sum (Prod.map F F) (hf.prodMap hf)
    (fun p => ‖M p.1 p.2‖^2) (fun _ => sq_nonneg _)
  conv_rhs at hs => rw [Fintype.sum_prod_type,← matHsNormSq_eq_sum,← matHsNorm_sq]
  have he (i) : (final M D *ᵥ v) i = M (F i.1) (F i.2) * v 0 := by
    simp [final,F,mulVec,dotProduct,ite_mul]
  unfold mass
  simp only [he,norm_mul,mul_pow,← Finset.sum_mul]
  have ht : ∑ p : Pre Λ Λ.length,‖M (F p.1) (F p.2)‖^2 ≤ 1 :=
    hs.trans (by nlinarith [matHsNorm_nonneg M])
  exact (mul_le_of_le_one_left (sq_nonneg _) ht).trans
    (single_le_sum (f := fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _) (mem_univ 0))

theorem stable {U : Atlas Λ D} (hu : ∀ i,Good M δ i (U i)) (hδ : 0 ≤ δ)
    (hm : matHsNorm M ≤ 1) : Stable (cores U) := by
  intro i v
  refine le_trans (b := ∑ a,∑ b,mass (nextMatrix U i a b *ᵥ v)) ?_ ?_
  · refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [cores,← mulVec_mulVec]
    exact mass_contract _ (inside hu hδ i).1.norm_star _
  apply (slice_mass _ _ _).trans
  by_cases he : i.val+1 = Λ.length
  · rw [he,at_last hu]
    exact final_mass hm v
  exact mass_contract _ (inside hu hδ ⟨i.val+1,by omega⟩).1.small _

theorem one_train (h : Accessible Λ M D δ) (hδ : 0 ≤ δ) (hm : matHsNorm M ≤ 1) :
    ∃ T : Core Λ D,Stable T ∧ matHsNorm (M - eval T) ≤ Λ.length*δ := by
  choose U hu using valid h
  have he := sweep hu hδ 0 (Nat.zero_le _)
  rw [partial_zero (at_first hu),Nat.cast_zero,sub_zero] at he
  exact ⟨_,stable hu hδ hm,he⟩


end JointAreaLaws.Trains
