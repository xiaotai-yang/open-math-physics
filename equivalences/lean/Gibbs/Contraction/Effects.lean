import Gibbs.Contraction.Diagonal

/-! # Two measurements suffice even when some outcomes are rare -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ : State μ} {Z : Op μ} {e : Op κ →⋆ₐ[ℂ] Op μ}
  {F : Op κ}

def Effect (X : Op κ) : Prop := X.PosSemidef ∧ ‖X‖ ≤ 1

lemma split (b : F.IsHermitian) (m : ‖F‖ ≤ 1) :
    ∃ P N S : Op κ, Effect P ∧ Effect N ∧ S.IsHermitian ∧ ‖S‖ ≤ 1 ∧
      F = P-N ∧ Commute S F ∧ F*S = P+N := by
  let H := Energy.ofHermitian F b
  have a : H.mat = F := Energy.ofHermitian_mat _ _
  let p := fun i => max (H.E i) 0
  let n := fun i => max (-H.E i) 0
  let s := fun i => if H.E i < 0 then (-1:ℝ) else 1
  have g (i : κ) := (H.energy_bound i).trans (a ▸ m : ‖H.mat‖ ≤ 1)
  have h (i : κ) : H.E i = p i - n i ∧ H.E i * s i = p i + n i := by
    unfold p n s
    split <;> constructor <;> rw [max_def,max_def] <;> split_ifs <;> linarith
  have c (i) : |p i| ≤ 1 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (le_abs_self _) (g i)) zero_le_one
  have k (i) : |n i| ≤ 1 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (neg_le_abs _) (g i)) zero_le_one
  rw [← a]
  refine ⟨diagTest H p,diagTest H n,diagTest H s,
    ⟨diag_psd H p (fun _ => le_max_right _ _),diag_bound H p c⟩,
    ⟨diag_psd H n (fun _ => le_max_right _ _),diag_bound H n k⟩,
    diag_herm H s,diag_bound H s (by intro i;unfold s;split <;> norm_num),?_,diag_comm H s,?_⟩
  · apply H.toBasis_injective
    rw [Energy.toBasis_mat,Energy.toBasis_sub,basis_test,basis_test,diagonal_sub]
    congr 1
    funext i
    rw [← Complex.ofReal_sub,(h i).1]
  · apply H.toBasis_injective
    rw [Energy.toBasis_mul,Energy.toBasis_mat,basis_test,diagonal_mul_diagonal,
      Energy.toBasis_add,basis_test,basis_test,diagonal_add]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,(h i).2,Complex.ofReal_add]

theorem Equation.effects (d : Equation ρ Z e F) (b : F.IsHermitian) (m : ‖F‖ ≤ 1)
    (z : ρ.mean Z = 0) :
    ∃ P N S : Op κ, Effect P ∧ Effect N ∧ S.IsHermitian ∧ ‖S‖ ≤ 1 ∧
      F = P-N ∧ ρ.mean (e P) = ρ.mean (e N) ∧
      ρ.mean (e P) + ρ.mean (e N) = ρ.mean (Z * e S) := by
  obtain ⟨P,N,S,p,n,a,c,x,k,y⟩ := split b m
  refine ⟨P,N,S,p,n,a,c,x,?_,?_⟩
  · have q := d.symmetric 1 (Commute.one_left _)
    rw [map_one,mul_one,mul_one,z,x,map_sub,State.mean_diff] at q
    exact sub_eq_zero.mp q.symm
  · rw [d.symmetric _ k,← map_mul,y,map_add,State.mean_add]

end Contraction
end Gibbs
