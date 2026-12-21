import JointAreaLaws.Slice

/-! Return to the original cut by fixing the indices of every misplaced
spin and every slab spin. The loss counts only these physical indices. -/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Finset
open scoped Kronecker

variable {ι κ M N U V : Type}

def cutSlice (X : Op ((ι × M) × (κ × N))) (a b : M × N) : Op (ι × κ) :=
  Matrix.of fun i j => X ((i.1,a.1),(i.2,a.2)) ((j.1,b.1),(j.2,b.2))

variable [DecidableEq U] [DecidableEq V]

def putSlice (u v : U × V) (X : Op (ι × κ)) : Op ((ι × U) × (κ × V)) :=
  Matrix.of fun i j => X (i.1.1,i.2.1) (j.1.1,j.2.1) *
    (Matrix.single u.1 v.1 (1:ℂ) i.1.2 j.1.2 * Matrix.single u.2 v.2 (1:ℂ) i.2.2 j.2.2)

variable [Fintype U] [Fintype V]

theorem restore_exact (X : Op ((ι × U) × (κ × V))) :
    X = ∑ u : U × V, ∑ v : U × V, putSlice u v (cutSlice X u v) := by
  ext ⟨⟨i,u⟩,⟨j,v⟩⟩ ⟨⟨i',u'⟩,⟨j',v'⟩⟩
  simp [Matrix.sum_apply,putSlice,cutSlice,Matrix.single_apply,Fintype.sum_prod_type,
    ite_and,mul_ite]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N] {x b : ℝ}

theorem Cheap.cutSlice [Nonempty ι] [Nonempty κ] {X : Op ((ι × M) × (κ × N))}
    (hx : 0 < x) (hx' : x ≤ 1) (h : Cheap (1/x) X b) (a d : M × N) :
    Cheap (1/x) (cutSlice X a d) b := by
  obtain ⟨_,⟨ν,inst,L,R,rfl,rfl⟩,hc⟩ := h
  refine ⟨_,⟨ν,inst,fun i => slice (L i) a.1 d.1,fun i => slice (R i) a.2 d.2,?_,rfl⟩,?_⟩
  · ext i j
    simp [JointAreaLaws.cutSlice,Matrix.sum_apply,slice,kroneckerMap_apply]
  · simp only [← sx_pos hx] at hc ⊢
    exact (sum_le_sum fun i _ => mul_le_mul (sx_slice hx hx' _ _ _) (sx_slice hx hx' _ _ _)
      (sx_nonneg _ _) (sx_nonneg _ _)).trans hc

theorem Cheap.putSlice {X : Op (ι × κ)} (hx : 0 < x)
    (h : Cheap (1/x) X b) (u v : U × V) : Cheap (1/x) (putSlice u v X) b := by
  obtain ⟨_,⟨ν,inst,L,R,rfl,rfl⟩,hc⟩ := h
  refine ⟨_,⟨ν,inst,fun i => matKron (L i) (Matrix.single u.1 v.1 1),
    fun i => matKron (R i) (Matrix.single u.2 v.2 1),?_,rfl⟩,?_⟩
  · ext i j
    simp only [JointAreaLaws.putSlice,of_apply,Matrix.sum_apply,kroneckerMap_apply,
      matKron,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  · simp only [← sx_pos hx,sx_tensor_unit hx] at hc ⊢
    exact hc

theorem Cheap.restore {X : Op ((ι × U) × (κ × V))} (hx : 0 < x)
    (h : ∀ u v : U × V, Cheap (1/x) (JointAreaLaws.cutSlice X u v) b) :
    Cheap (1/x) X ((Fintype.card (U × V) : ℝ)^2 * b) := by
  have he := Cheap.sum univ _ (fun _ : U × V => ∑ _ : U × V, b) (fun u _ =>
    Cheap.sum univ _ (fun _ : U × V => b) (fun v _ => (h u v).putSlice hx u v))
  rw [← restore_exact] at he
  simpa only [sum_const,card_univ,nsmul_eq_mul,sq,mul_assoc] using he

end JointAreaLaws
