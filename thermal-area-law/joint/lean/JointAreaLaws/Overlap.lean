import JointAreaLaws.Locality

/-!
Identifying the common algebra on the buffer. On AB and BC we put B
first so both reductions use the same partial trace operation.
-/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Finset Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

def restrictTo (e : ι × κ ≃ α) (X : Op α) := matPtrace2 (X.submatrix e e)
abbrev includeAt (e : ι × κ ≃ α) := onFactor e.symm

theorem restrict_pair (e : ι × κ ≃ α) (X : Op α) (M : Op ι) :
    trace (restrictTo e X * M) = trace (X * includeAt e M) := by
  rw [restrictTo, ← trace_mul_matKron_left,← trace_relabel e (X * _),
    ← submatrix_mul_equiv _ _ _ e]
  simp only [includeAt,onFactor_apply,submatrix_submatrix,Equiv.symm_comp_self,
    submatrix_id_id]
  rfl

omit [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq κ] [DecidableEq α] in
theorem restrict_star (e : ι × κ ≃ α) (X : Op α) :
    restrictTo e Xᴴ = (restrictTo e X)ᴴ := by
  ext i j
  simp [restrictTo,matPtrace2,conjTranspose_apply]

theorem trace_ext {X Y : Op ι} (h : ∀ M, trace (X*M) = trace (Y*M)) : X = Y := by
  ext i j
  have e := h (Matrix.single j i 1)
  rwa [trace_mul_comm, trace_mul_comm Y, trace_single_mul, trace_single_mul,
    one_smul,one_smul] at e

theorem restrict_mul (e : ι × κ ≃ α) (X : Op α) (M : Op ι) :
    restrictTo e (X * includeAt e M) = restrictTo e X * M := by
  apply trace_ext
  intro N
  rw [restrict_pair,Matrix.mul_assoc,← map_mul,Matrix.mul_assoc,restrict_pair]

theorem restrict_mul' (e : ι × κ ≃ α) (X : Op α) (M : Op ι) :
    restrictTo e (includeAt e M * X) = M * restrictTo e X := by
  apply trace_ext
  intro N
  rw [restrict_pair,trace_mul_cycle, ← map_mul,trace_mul_cycle M,trace_mul_comm,trace_mul_comm (N*M),restrict_pair]

namespace Box.Window
variable {D d R r : ℕ} {b : ℝ} {Λ : Box D d} (W : Λ.Window R b)

theorem leftSplit : W.B ∪ W.A = W.AB := by
  ext i
  have h : i ∈ W.A → i ∈ W.AB := fun a => mem_compl.mpr (disjoint_left.mp W.disjoint a)
  simp only [B,BC,mem_union,mem_inter,mem_compl]
  simp [AB] at h
  tauto

theorem rightSplit : W.B ∪ W.C = W.BC := by
  ext i
  have h : i ∈ W.C → i ∈ W.BC := fun c => W.sub c
  simp only [B,AB,mem_union,mem_inter,mem_compl]
  simp [BC] at h
  tauto

theorem disjoint_leftB : Disjoint W.B W.A :=
  disjoint_left.mpr fun _ h => mem_compl.mp (mem_inter.mp h).2
theorem disjoint_rightB : Disjoint W.B W.C :=
  disjoint_left.mpr fun _ h => mem_compl.mp (mem_inter.mp h).1

abbrev el := Λ.partition W.leftSplit W.disjoint_leftB
abbrev er := Λ.partition W.rightSplit W.disjoint_rightB

theorem incL (M : Op (Λ.Basis W.B)) :
    Λ.alg W.AB (includeAt W.el M) = Λ.alg W.B M :=
  Λ.lift_partition _ _ M

theorem incR (M : Op (Λ.Basis W.B)) :
    Λ.alg W.BC (includeAt W.er M) = Λ.alg W.B M :=
  Λ.lift_partition _ _ M

def triple : Λ.Basis W.A × (Λ.Basis W.B × Λ.Basis W.C) ≃ Λ.Config :=
  (Equiv.prodCongr (Equiv.refl _) W.er).trans (Λ.split W.A)

theorem tripleA (a m c) (i : ↥W.A) : W.triple (a,m,c) i.val = a i :=
  Λ.split_in _ _ _ i.property

theorem tripleB (a m c) (i : ↥W.B) : W.triple (a,m,c) i.val = m i := by
  have hi : i.val ∉ W.A := mem_compl.mp (mem_inter.mp i.property).2
  change Λ.split W.A (a,W.er (m,c)) i.val = m i
  rw [Λ.split_out _ _ _ hi]
  exact dif_pos i.property

theorem tripleC (a m c) (i : ↥W.C) : W.triple (a,m,c) i.val = c i := by
  have hi : i.val ∉ W.A := mem_compl.mp (W.sub i.property)
  change Λ.split W.A (a,W.er (m,c)) i.val = c i
  rw [Λ.split_out _ _ _ hi]
  exact dif_neg (disjoint_right.mp W.disjoint_rightB i.property)

theorem tripleL (a m c) :
    ((Λ.split W.AB).symm (W.triple (a,m,c))).1 = W.el (m,a) := by
  apply W.el.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Prod.ext (funext (W.tripleB a m c)) (funext (W.tripleA a m c))

theorem tripleR (a m c) :
    ((Λ.split W.BC).symm (W.triple (a,m,c))).1 = W.er (m,c) := by
  apply W.er.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Prod.ext (funext (W.tripleB a m c)) (funext (W.tripleC a m c))

theorem left_entry (L : Op (Λ.Basis W.AB)) (a m c a' m' c') :
    Λ.alg W.AB L (W.triple (a,m,c)) (W.triple (a',m',c')) =
      L (W.el (m,a)) (W.el (m',a')) * (if c = c' then 1 else 0) := by
  have he : (∀ i, i ∉ W.AB → W.triple (a,m,c) i = W.triple (a',m',c') i) ↔ c = c' := by
    constructor
    · intro h
      funext i
      rw [← W.tripleC a m c i,← W.tripleC a' m' c' i]
      exact h i.val (by simp [AB])
    · rintro rfl i hi
      have h : i ∈ W.C := by simpa [AB] using hi
      rw [W.tripleC a m _ ⟨i,h⟩,W.tripleC a' m' _ ⟨i,h⟩]
  change Λ.lift W.AB L _ _ = _
  simp only [lift_apply,tripleL,he]

theorem right_entry (R' : Op (Λ.Basis W.BC)) (a m c a' m' c') :
    Λ.alg W.BC R' (W.triple (a,m,c)) (W.triple (a',m',c')) =
      R' (W.er (m,c)) (W.er (m',c')) * (if a = a' then 1 else 0) := by
  have he : (∀ i, i ∉ W.BC → W.triple (a,m,c) i = W.triple (a',m',c') i) ↔ a = a' := by
    constructor
    · intro h
      funext i
      rw [← W.tripleA a m c i,← W.tripleA a' m' c' i]
      exact h i.val (by simp [BC])
    · rintro rfl i hi
      have h : i ∈ W.A := by simpa [BC] using hi
      rw [W.tripleA _ m c ⟨i,h⟩,W.tripleA _ m' c' ⟨i,h⟩]
  change Λ.lift W.BC R' _ _ = _
  simp only [lift_apply,tripleR,he]

theorem overlap (L : Op (Λ.Basis W.AB)) (R' : Op (Λ.Basis W.BC)) :
    trace (Λ.alg W.AB L * Λ.alg W.BC R') = trace (restrictTo W.el L * restrictTo W.er R') := by
  rw [← trace_relabel W.triple, ← submatrix_mul_equiv _ _ _ W.triple,trace_pair,trace_pair]
  simp only [Fintype.sum_prod_type,submatrix_apply,left_entry,right_entry,mul_ite,ite_mul,
    mul_zero,zero_mul,mul_one]
  simp only [sum_ite_irrel,sum_const_zero,sum_ite_eq,sum_ite_eq',mem_univ,if_true,restrictTo,matPtrace2,submatrix_apply,
    sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

end Box.Window
end JointAreaLaws
