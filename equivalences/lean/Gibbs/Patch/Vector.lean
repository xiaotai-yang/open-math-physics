import Gibbs.Patch.Permutation

/-! # The global purifications are pure after grouping the two replicas -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ : State μ} {δ : ℝ} {U V : Op μ}

lemma pass_pure (p : Pure ρ) (q : ρ.mat = σ.mat) : Pure σ := by
  obtain ⟨x,h⟩ := p
  exact ⟨x,(show x*xᴴ = ρ.mat from h).trans q⟩

lemma product_pure {τ : State κ} (p : Pure ρ) (q : Pure τ) : Pure (ρ.prod τ) := by
  obtain ⟨x,h⟩ := p
  obtain ⟨y,k⟩ := q
  let u : Ket (μ × κ) := Matrix.of fun i _ => x i.1 () * y i.2 ()
  refine ⟨u,?_⟩
  rw [Renders,State.prod_mat,← show x*xᴴ = ρ.mat from h,← show y*yᴴ = τ.mat from k]
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  simp only [u,kronecker_apply,mul_apply,Matrix.of_apply,conjTranspose_apply,
    Fintype.sum_unique,StarMul.star_mul]
  change x i () * y a () * (star (y b ()) * star (x j ())) =
    x i () * star (x j ()) * (y a () * star (y b ()))
  ring

lemma relabel_back (e : κ ≃ μ) (ρ : State μ) (X : Op κ) :
    (ρ.relabel e).mean X = ρ.mean (renameOp e.symm X) := by
  have t := ρ.relabel_mean e (X.submatrix e.symm e.symm)
  simp only [submatrix_submatrix,Equiv.symm_comp_self,submatrix_id_id] at t
  exact t

lemma relabel_doubled [Nonempty μ] [Nonempty κ] (e : κ ≃ μ) (ρ : State μ) :
    (purification (ρ.relabel e)).mat =
      ((purification ρ).relabel (Equiv.prodCongr e e)).mat := by
  unfold purification
  rw [← show Alignment.vec ((ρ.relabel e).eval Real.sqrt) *
      (Alignment.vec ((ρ.relabel e).eval Real.sqrt))ᴴ = _ from vec_density _,
    State.relabel_mat,← show Alignment.vec (ρ.eval Real.sqrt) *
      (Alignment.vec (ρ.eval Real.sqrt))ᴴ = _ from vec_density _,State.relabel_eval]
  exact submatrix_mul_equiv (Alignment.vec (ρ.eval Real.sqrt)) (Alignment.vec (ρ.eval Real.sqrt))ᴴ
    (Equiv.prodCongr e e) (Equiv.refl Unit) (Equiv.prodCongr e e)

end Patch
end Gibbs
