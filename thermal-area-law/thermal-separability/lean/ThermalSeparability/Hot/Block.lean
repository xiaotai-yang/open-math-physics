import ThermalSeparability.Basic
import JointAreaLaws.Functional

/-!
# Slicing an operator at a single site

On a region U containing x, the (i,j)-block with respect to x is
supported on U \\ {x}. Its Euclidean operator norm is at most that of
the original matrix. The coordinate-isometry argument is adapted from
`Gibbs.Copy.Blocks`, without the sampler-specific hypotheses.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Finset Gibbs JointAreaLaws CkgGap
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem slice_contract [Nonempty α] (X : Op β) (f g : α → β)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖X.submatrix f g‖ ≤ ‖X‖ := by
  let P (j : α → β) := (1 : Op β).submatrix id j
  have hn (j : α → β) (hj : Function.Injective j) : ‖P j‖ ≤ 1 := by
    have he : (P j)ᴴ * P j = 1 := by
      unfold P
      rw [conjTranspose_submatrix,conjTranspose_one,
        show id = (Equiv.refl β : β → β) from rfl, submatrix_mul_equiv,one_mul,submatrix_one j hj]
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, he, norm_one,one_pow]
  have he : (P f)ᴴ * X * P g = X.submatrix f g := by
    unfold P
    rw [conjTranspose_submatrix,conjTranspose_one]
    have h : (1 : Op β).submatrix f id * X = X.submatrix f id := by
      simpa only [one_mul,Equiv.coe_refl,submatrix_id_id] using
        submatrix_mul_equiv (1 : Op β) X f (Equiv.refl β) id
    rw [h,show id = (Equiv.refl β : β → β) from rfl, submatrix_mul_equiv,mul_one]
  rw [← he]
  apply (l2_opNorm_mul _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (hn _ hg)).trans
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_left (norm_nonneg _) (hn _ hf)

end

variable {D d : ℕ} {Λ : Box D d} {U V S : Λ.Region}

theorem lift_partition_right (h : U ∪ V = S) (dis : Disjoint U V) (B : Op (Λ.Basis V)) :
    Λ.lift S (((1 : Op (Λ.Basis U)) ⊗ₖ B).submatrix
      (Λ.partition h dis).symm (Λ.partition h dis).symm) = Λ.lift V B := by
  have h' : V ∪ U = S := (union_comm _ _).trans h
  rw [← Λ.lift_partition h' dis.symm B]
  congr 1
  ext i j : 1
  exact mul_comm _ _

theorem lift_pair (h : U ∪ V = S) (dis : Disjoint U V)
    (A : Op (Λ.Basis U)) (B : Op (Λ.Basis V)) :
    Λ.lift S ((A ⊗ₖ B).submatrix (Λ.partition h dis).symm (Λ.partition h dis).symm) =
      Λ.lift U A * Λ.lift V B := by
  rw [← Λ.lift_partition h dis A, ← lift_partition_right h dis B]
  let p := Λ.partition h dis
  change Λ.alg S _ = Λ.alg S _ * Λ.alg S _
  rw [← map_mul, submatrix_mul_equiv, ← mul_kronecker_mul, mul_one,one_mul]

theorem pair_blocks {X : Op Λ.Config} (hx : Λ.Supported S X)
    (h : U ∪ V = S) (dis : Disjoint U V) :
    ∃ B : Λ.Basis U → Λ.Basis U → Op Λ.Config,
      (∀ i j, Λ.Supported V (B i j)) ∧
      (∀ i j, ‖B i j‖ ≤ ‖X‖) ∧
      X = ∑ i, ∑ j, Λ.lift U (Matrix.single i j 1) * B i j := by
  obtain ⟨L,rfl⟩ := hx
  let p := Λ.partition h dis
  let f (i : Λ.Basis U) (z : Λ.Basis V) := p (i,z)
  have inj (i : Λ.Basis U) : Function.Injective (f i) :=
    fun _ _ hh => congrArg Prod.snd (p.injective hh)
  let M (i j : Λ.Basis U) := L.submatrix (f i) (f j)
  refine ⟨fun i j => Λ.lift V (M i j), fun i j => ⟨_,rfl⟩, ?_, ?_⟩
  · intro i j
    change ‖Λ.alg V (M i j)‖ ≤ ‖Λ.alg S L‖
    rw [Box.alg_norm, Box.alg_norm]
    exact slice_contract L _ _ (inj i) (inj j)
  · have decomp : L = ∑ i, ∑ j, ((Matrix.single i j 1 ⊗ₖ M i j).submatrix p.symm p.symm) := by
      ext a b : 1
      obtain ⟨⟨i,x⟩,rfl⟩ := p.surjective a
      obtain ⟨⟨j,y⟩,rfl⟩ := p.surjective b
      simp [Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply, ite_and, ite_mul,
        M, f]
    calc
      Λ.lift S L = Λ.alg S (∑ i, ∑ j,
          ((Matrix.single i j 1 ⊗ₖ M i j).submatrix p.symm p.symm)) :=
        congrArg (Λ.alg S) decomp
      _ = _ := by
        simp only [map_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
          lift_pair h dis _ _

end ThermalSeparability
