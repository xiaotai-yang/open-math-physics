import ThermalSeparability.Small.Compression

/-! Amplify an observable embedding by a finite reference. Transpose
on the full image at the far edge preserves the operator norm. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X]
  [DecidableEq Y] [DecidableEq E] {ε δ : ℝ}

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] in
def cell (M : Op (A × C)) (i j : A) :=
  M.submatrix (fun y => (i,y)) (fun y => (j,y))

def expand (j : Op C →⋆ₐ[ℂ] Op Y) (M : Op (A × C)) : Op (A × Y) :=
  Matrix.of fun a b => j (cell M a.1 b.1) a.2 b.2

omit [DecidableEq A] [DecidableEq C] in
theorem cell_mul (M N : Op (A × C)) (i j : A) :
    cell (M*N) i j = ∑ a, cell M i a * cell N a j := by
  ext x y : 1
  simp only [cell,submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]

omit [Fintype A] [Fintype C] in
theorem cell_one (i j : A) : cell (1 : Op (A × C)) i j = if i=j then 1 else 0 := by
  ext x y : 1
  simp [cell,one_apply,ite_and]
  split_ifs <;> simp_all [one_apply]

theorem cell_le [Nonempty C] (M : Op (A × C)) (i j : A) : ‖cell M i j‖ ≤ ‖M‖ :=
  slice_contract _ _ _ (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => congrArg Prod.snd h)

def amplify (A : Type) [Fintype A] [DecidableEq A] (j : Op C →⋆ₐ[ℂ] Op Y) :
    Op (A × C) →⋆ₐ[ℂ] Op (A × Y) :=
  { AlgHom.mk'
      { toFun := expand j
        map_zero' := by
          ext a b : 1
          change j (0:Op C) a.2 b.2 = _
          rw [map_zero];rfl
        map_one' := by
          ext ⟨a,x⟩ ⟨b,y⟩ : 1
          simp [expand,cell_one,apply_ite j,one_apply,ite_and]
          split_ifs <;> simp_all [one_apply]
        map_add' := fun M N => by
          ext a b : 1
          change j (cell M a.1 b.1 + cell N a.1 b.1) a.2 b.2 = _
          rw [map_add];rfl
        map_mul' := fun M N => by
          ext a b : 1
          simp only [expand,of_apply,cell_mul,map_sum,map_mul,Matrix.sum_apply,
            Matrix.mul_apply,Fintype.sum_prod_type] }
      (fun z M => by
        ext a b : 1
        change j (z • cell M a.1 b.1) a.2 b.2 = _
        rw [map_smul];rfl) with
    map_star' := fun M => by
      ext a b : 1
      change j ((cell M b.1 a.1)ᴴ) a.2 b.2 = _
      rw [embed_star];rfl }

theorem amplify_first (M : Op (A × C)) :
    amplify A (fstOp C E) M = extend A C E M := rfl

def motion {U : Op Y} (h : U ∈ unitaryGroup _ ℂ) : Op Y →⋆ₐ[ℂ] Op Y :=
  (Unitary.conjStarAlgAut ℂ (Op Y) ⟨U,h⟩)

theorem motion_apply {U : Op Y} (h : U ∈ unitaryGroup _ ℂ) (M : Op Y) :
    motion h M = U * M * Uᴴ := rfl

end ThermalSeparability.Small
