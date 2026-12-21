import ThermalSeparability.Separable.Compact

/-!
# From individual tests to one comparison state

For a finite list the achievable score vectors are compact and convex.
Separation from the negative orthant gives a probability distribution
on the tests. Compactness then gives the statement for all tests.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

section
variable {I : Type} [Fintype I]

theorem orthant {s : Set (I → ℝ)} (hs : Convex ℝ s) (ht : IsCompact s) (he : s.Nonempty)
    (hf : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∃ y ∈ s, (∑ i, w i * y i) ≤ 0) :
    ∃ y ∈ s, ∀ i, y i ≤ 0 := by
  classical
  by_contra! hn
  have hdis : Disjoint (Set.Iic (0:I → ℝ)) s := by
    rw [Set.disjoint_left]
    intro y hy hys
    obtain ⟨i,hi⟩ := hn y hys
    exact hi.not_ge (hy i)
  obtain ⟨F,u,v,h₁,huv,h₂⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic _) isClosed_Iic hs ht hdis
  have hu : 0 < u := by simpa using h₁ 0 Set.self_mem_Iic
  let b (i : I) : I → ℝ := Pi.single i 1
  let a (i : I) := F (b i)
  have ha (i : I) : 0 ≤ a i := by
    by_contra! hneg
    have hm : (u/a i) • b i ∈ Set.Iic (0:I → ℝ) := by
      intro j
      simp only [Pi.smul_apply,smul_eq_mul,b,Pi.single_apply,Pi.zero_apply]
      split
      · simpa using (div_nonpos_of_nonneg_of_nonpos hu.le hneg.le)
      · simp
    have e := h₁ _ hm
    rw [map_smul,smul_eq_mul,show F (b i) = a i from rfl,div_mul_cancel₀ _ hneg.ne] at e
    exact e.false
  have expand (y : I → ℝ) : (∑ i, a i * y i) = F y := by
    have hdec : ∑ i, y i • b i = y := by
      funext j
      simp [b,Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_rhs => rw [← hdec,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  let t := ∑ i, a i
  have hp : 0 < t := by
    apply lt_of_le_of_ne (sum_nonneg fun i _ => ha i)
    intro h
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (f := a) (fun i _ => ha i)).mp h.symm
    obtain ⟨y,hy⟩ := he
    have h₃ := h₂ y hy
    rw [← expand] at h₃
    simp only [hz _ (mem_univ _),zero_mul,sum_const_zero] at h₃
    linarith
  obtain ⟨y,hy,he⟩ := hf (fun i => a i / t) (fun i => div_nonneg (ha i) hp.le)
    (by rw [← Finset.sum_div]; exact div_self hp.ne')
  simp only [div_mul_eq_mul_div,←Finset.sum_div,expand] at he
  exact (not_le.mpr (div_pos (hu.trans (huv.trans (h₂ y hy))) hp)) he

end

variable {A : Type} [Fintype A]

def evaluation (M : Op A) : Op A →ₗ[ℝ] ℝ where
  toFun X := (trace (M*X)).re
  map_add' X Y := by rw [Matrix.mul_add,trace_add,Complex.add_re]
  map_smul' c X := by
    rw [mul_smul_comm,trace_smul,RingHom.id_apply]
    exact (show (c • (M*X).trace).re = c * (M*X).trace.re by simp)

theorem eval_swap (X Y : Op A) : evaluation X Y = evaluation Y X :=
  congrArg Complex.re (trace_mul_comm _ _)

theorem finite_minimax (S T : Set (Op A)) (hc : Convex ℝ S) (ht : IsCompact S)
    (hne : S.Nonempty) (hT : Convex ℝ T) (X : Op A) (ε : ℝ)
    (h : ∀ M ∈ T, ∃ Y ∈ S, evaluation M (X-Y) ≤ ε)
    {I : Type} [Fintype I] (M : I → Op A) (hm : ∀ i, M i ∈ T) :
    ∃ Y ∈ S, ∀ i, evaluation (M i) (X-Y) ≤ ε := by
  let f : Op A → (I → ℝ) := fun Y i => evaluation (M i) (X-Y) - ε
  have cv : Convex ℝ (f '' S) := by
    rintro _ ⟨Y,hY,rfl⟩ _ ⟨Z,hZ,rfl⟩ a b ha hb hab
    refine ⟨_, hc hY hZ ha hb hab,?_⟩
    funext i
    simp only [f,Pi.add_apply,Pi.smul_apply, map_sub,map_add,map_smul,smul_eq_mul]
    linear_combination (ε - evaluation (M i) X) * hab
  have co : Continuous f := by
    apply continuous_pi
    intro i
    exact (((evaluation (M i)).continuous_of_finiteDimensional.comp
      (continuous_const.sub continuous_id))).sub continuous_const
  have select (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
      ∃ y ∈ f '' S, ∑ i, w i * y i ≤ 0 := by
    have hh := hT.sum_mem (t := univ) (fun i _ => hw i) hs (fun i _ => hm i)
    obtain ⟨Y,hY,he⟩ := h _ hh
    refine ⟨f Y, ⟨Y,hY,rfl⟩, ?_⟩
    rw [eval_swap,map_sum] at he
    simp only [map_smul,smul_eq_mul] at he
    simp only [f,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
    apply sub_nonpos.mpr
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => congrArg (w i * ·) (eval_swap _ _))) he
  obtain ⟨_,⟨Y,hY,rfl⟩,hy⟩ := orthant cv (ht.image co) (hne.image f) select
  exact ⟨Y,hY,fun i => sub_nonpos.mp (hy i)⟩

theorem minimax (S T : Set (Op A)) (hc : Convex ℝ S) (ht : IsCompact S)
    (hne : S.Nonempty) (hT : Convex ℝ T) (X : Op A) (ε : ℝ)
    (h : ∀ M ∈ T, ∃ Y ∈ S, evaluation M (X-Y) ≤ ε) :
    ∃ Y ∈ S, ∀ M ∈ T, evaluation M (X-Y) ≤ ε := by
  let P (m : ↥T) := {Y | evaluation m.val (X-Y) ≤ ε}
  have hs (m : ↥T) : IsClosed (P m) :=
    isClosed_le ((evaluation _).continuous_of_finiteDimensional.comp
      (continuous_const.sub continuous_id)) continuous_const
  have he (t : Finset ↥T) : (S ∩ ⋂ i ∈ t, P i).Nonempty := by
    obtain ⟨Y,hY,hy⟩ := finite_minimax S T hc ht hne hT X ε h
      (fun i : ↥t => i.val.val) (fun i => i.val.property)
    exact ⟨Y,hY,Set.mem_iInter₂.mpr fun m hm => hy ⟨m,hm⟩⟩
  obtain ⟨Y,hY,hy⟩ := ht.inter_iInter_nonempty P hs he
  exact ⟨Y,hY,fun m hm => Set.mem_iInter.mp hy ⟨m,hm⟩⟩

end ThermalSeparability
