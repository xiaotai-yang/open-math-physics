import JointAreaLaws.Horizontal

/-!
The ordered norm in the real-time locality proposition. Both operands act
on the buffer. Taking the infimum over finite decompositions, in the
specified order, gives a norm whose supporting functions are admissible
tests in the locality estimate.
-/
noncomputable section
namespace JointAreaLaws

open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker

theorem supporting_form {E : Type} [AddCommGroup E] [Module ℂ E] (p : Seminorm ℂ E) (x : E) :
    ∃ f : E →ₗ[ℂ] ℂ, ‖f x‖ = p x ∧ ∀ y, ‖f y‖ ≤ p y := by
  letI := AddGroupSeminorm.toSeminormedAddCommGroup p.toAddGroupSeminorm
  letI : NormedSpace ℂ E := NormedSpace.mk (fun a x => (p.smul' a x).le)
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℂ x
  refine ⟨g.toLinearMap,?_,fun y => (g.le_opNorm y).trans
    (mul_le_of_le_one_left (norm_nonneg _) hg)⟩
  change ‖g x‖ = ‖x‖
  rw [he,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]

namespace Box
variable {D d R : ℕ} {Λ : Box D d} {A C : Λ.Region} {X Y : Op Λ.Config} {a b : ℝ}

def orderedCosts (A C : Λ.Region) (X : Op Λ.Config) : Set ℝ :=
  {c | ∃ (I : Type) (_ : Fintype I) (L M : I → Op Λ.Config),
    (∀ i,Λ.Supported Cᶜ (L i)) ∧ (∀ i,Λ.Supported Aᶜ (M i)) ∧
    X = ∑ i,L i * M i ∧ c = ∑ i,‖L i‖*‖M i‖}

def ordered (A C : Λ.Region) (X : Op Λ.Config) := sInf (orderedCosts A C X)

theorem ordered_cost (h : a ∈ orderedCosts A C X) : ‖X‖ ≤ a := by
  obtain ⟨I,_,L,M,_,_,rfl,rfl⟩ := h
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_mul_le _ _)

theorem ordered_le (h : a ∈ orderedCosts A C X) : ordered A C X ≤ a :=
  csInf_le ⟨‖X‖,fun _ => ordered_cost⟩ h

theorem single_order (hl : Λ.Supported Cᶜ X) (hm : Λ.Supported Aᶜ Y) :
    ordered A C (X*Y) ≤ ‖X‖*‖Y‖ :=
  ordered_le ⟨Unit,inferInstance,fun _ => X,fun _ => Y,fun _ => hl,fun _ => hm,
    by simp,by simp⟩

theorem combine_order (hx : a ∈ orderedCosts A C X) (hy : b ∈ orderedCosts A C Y) :
    a+b ∈ orderedCosts A C (X+Y) := by
  obtain ⟨I,_,L,M,hL,hM,rfl,rfl⟩ := hx
  obtain ⟨J,_,N,P,hN,hP,rfl,rfl⟩ := hy
  refine ⟨I ⊕ J,inferInstance,Sum.elim L N,Sum.elim M P,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact hL i
    exact hN j
  · rintro (i|j)
    · exact hM i
    exact hP j
  · rw [Fintype.sum_sum_type];rfl
  rw [Fintype.sum_sum_type];rfl

theorem scale_order (z : ℂ) (hx : a ∈ orderedCosts A C X) :
    ‖z‖*a ∈ orderedCosts A C (z • X) := by
  obtain ⟨I,_,L,M,hL,hM,rfl,rfl⟩ := hx
  refine ⟨I,inferInstance,fun i => z • L i,M,fun i => (hL i).smul _,hM,?_,?_⟩
  · simp only [Finset.smul_sum,Matrix.smul_mul]
  simp only [norm_smul,Finset.mul_sum,mul_assoc]

variable (hd : Disjoint A C)
include hd

theorem ordered_nonempty (X : Op Λ.Config) : (orderedCosts A C X).Nonempty := by
  obtain ⟨L,M,e,_,_⟩ := schmidt_decomposition (Λ.across A X)
  have ha : A ⊆ Cᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp hd hi)
  exact ⟨_,_,inferInstance,fun i => Λ.alg A (L i),fun i => Λ.alg Aᶜ (M i),
    fun i => (show Λ.Supported A (Λ.alg A (L i)) from ⟨_,rfl⟩).mono ha,
    fun _ => ⟨_,rfl⟩,joined_sum L M e,rfl⟩

theorem ordered_lower (X : Op Λ.Config) : ‖X‖ ≤ ordered A C X :=
  le_csInf (ordered_nonempty hd X) fun _ => ordered_cost

theorem ordered_add (X Y : Op Λ.Config) :
    ordered A C (X+Y) ≤ ordered A C X + ordered A C Y := by
  apply sub_le_iff_le_add'.mp
  apply le_csInf (ordered_nonempty hd Y)
  intro b hb
  apply sub_le_iff_le_add'.mpr
  apply sub_le_iff_le_add.mp
  apply le_csInf (ordered_nonempty hd X)
  intro a ha
  exact sub_le_iff_le_add.mpr (ordered_le (combine_order ha hb))

theorem ordered_scale (z : ℂ) (X : Op Λ.Config) :
    ordered A C (z • X) ≤ ‖z‖ * ordered A C X := by
  by_cases h : z = 0
  · rw [h,norm_zero,zero_mul,zero_smul]
    simpa using single_order (Supported.zero Cᶜ) (Supported.zero Aᶜ)
  apply (div_le_iff₀' (norm_pos_iff.mpr h)).mp
  exact le_csInf (ordered_nonempty hd X) fun _ hx =>
    (div_le_iff₀' (norm_pos_iff.mpr h)).mpr (ordered_le (scale_order _ hx))

theorem ordered_smul (z : ℂ) (X : Op Λ.Config) :
    ordered A C (z • X) = ‖z‖ * ordered A C X := by
  apply (ordered_scale hd z X).antisymm
  by_cases h : z=0
  · rw [h,norm_zero,zero_mul];exact (norm_nonneg _).trans (ordered_lower hd _)
  have ht := ordered_scale hd z⁻¹ (z • X)
  rw [inv_smul_smul₀ h,norm_inv,← div_eq_inv_mul,le_div_iff₀' (norm_pos_iff.mpr h)] at ht
  exact ht

def orderedSeminorm (hd : Disjoint A C) : Seminorm ℂ (Op Λ.Config) :=
  Seminorm.of (ordered A C) (ordered_add hd) (ordered_smul hd)

omit hd in
theorem ordered_test (W : Λ.Window R b) (X : Op Λ.Config) :
    ∃ f : Window.TestFn Λ,W.Ordered f ∧ ‖f X‖ = ordered W.A W.C X := by
  obtain ⟨f,hf,h⟩ := supporting_form (orderedSeminorm W.disjoint) X
  refine ⟨f.toContinuousLinearMap,?_,hf⟩
  intro L M hl hm h₁ h₂
  exact (h (L*M)).trans ((single_order hl hm).trans (mul_le_one₀ h₁ (norm_nonneg _) h₂))

end Box
end JointAreaLaws
