import JointAreaLaws.Conditioning.View

/-! Transporting supported couplings by local embeddings, including norm and Hermiticity after removing unused factors. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Cells Step
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Nonempty C] [Fintype D] [DecidableEq D] [Nonempty D]

def Exact (f : Op A →⋆ₐ[ℂ] Op B) := ∀ M,‖f M‖ = ‖M‖

def Inside (f : Op A →⋆ₐ[ℂ] Op B) (H : Op B) := ∃ M, f M = H

variable {f : Op A →⋆ₐ[ℂ] Op B} {g : Op B →⋆ₐ[ℂ] Op C}

omit [Nonempty A] [Nonempty B] [Nonempty C] in
theorem Exact.comp (hg : Exact g) (hf : Exact f) : Exact (g.comp f) :=
  fun M => (hg _).trans (hf M)

omit [Nonempty B] in
theorem Exact.on (e : B ≃ A × C) : Exact (onFactor e) := by
  intro M
  let u : C := Classical.arbitrary C
  let i : A → B := fun a => e.symm (a,u)
  have hi : Function.Injective i := fun a b h => (Prod.mk.inj (e.symm.injective h)).1
  have he : (onFactor e M).submatrix i i = M := by
    ext a b;simp [i,onFactor_apply,kroneckerMap_apply]
  exact le_antisymm (embed_norm _ _) (by simpa only [he] using Search.restrict_norm i hi (onFactor e M))

omit [Nonempty A] [Nonempty B] in
theorem Exact.rename (e : B ≃ A) : Exact (renameOp e) := by
  intro M
  have he : renameOp e.symm (renameOp e M) = M := by
    ext x y;change M (e (e.symm x)) (e (e.symm y)) = _;simp
  exact le_antisymm (embed_norm _ _) ((le_of_eq (congrArg norm he.symm)).trans (embed_norm _ _))

omit [Nonempty A] [Nonempty B] in
theorem Exact.injective (hf : Exact f) : Function.Injective f := by
  intro a b h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hf,map_sub,h,sub_self,norm_zero]))

omit [Nonempty A] [Nonempty B] in
theorem Exact.herm (hf : Exact f) {M : Op A} (hh : (f M).IsHermitian) : M.IsHermitian := by
  apply hf.injective
  rw [← star_eq_conjTranspose,map_star,star_eq_conjTranspose,hh.eq]

namespace Inside

variable {M N : Op B}

omit [Nonempty A] [Nonempty B] in
theorem add (h : Inside f M) (k : Inside f N) : Inside f (M+N) := by
  obtain ⟨P,rfl⟩ := h;obtain ⟨Q,rfl⟩ := k;exact ⟨_,map_add _ _ _⟩

omit [Nonempty A] [Nonempty B] in
theorem mul (h : Inside f M) (k : Inside f N) : Inside f (M*N) := by
  obtain ⟨P,rfl⟩ := h;obtain ⟨Q,rfl⟩ := k;exact ⟨_,map_mul _ _ _⟩

omit [Nonempty A] [Nonempty B] in
theorem zero (f : Op A →⋆ₐ[ℂ] Op B) : Inside f 0 := ⟨0,map_zero _⟩

omit [Nonempty A] [Nonempty B] in
theorem sum {I : Type} (s : Finset I) (M : I → Op B) (h : ∀ i ∈ s, Inside f (M i)) :
    Inside f (∑ i ∈ s,M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact zero _
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h _ (by simp)).add (ih fun i hi => h _ (by simp [hi]))

omit [Nonempty C] [Nonempty D] [Nonempty A] [Nonempty B] in
theorem pair (e : Op (C × D) →⋆ₐ[ℂ] Op B)
    (hl : ∀ P,Inside f (e (leftOp C D P))) (hr : ∀ Q,Inside f (e (rightOp C D Q)))
    (M : Op (C × D)) : Inside f (e M) := by
  obtain ⟨P,Q,he,_⟩ := schmidt_decomposition M
  rw [he,map_sum]
  refine sum _ _ fun i _ => ?_
  rw [← cross,map_mul]
  exact (hl _).mul (hr _)

omit [Nonempty A] [Nonempty B] [Nonempty C] in
theorem larger {M : Op C} (h : Inside (g.comp f) M) : Inside g M :=
  let ⟨P,hP⟩ := h;⟨f P,hP⟩

end Inside

def factor {I : Type} [Fintype I] [DecidableEq I] (i : I) (A : Type) [Fintype A] [DecidableEq A] :=
  onFactor (funSplitAt i A)

omit [Nonempty A] in
theorem factor_eq {I : Type} [Fintype I] [DecidableEq I] (i : I) (M : Op A) :
    factor i A M = oneFactor i M := (Replica.single_map _ _).symm


end JointAreaLaws.Segment
