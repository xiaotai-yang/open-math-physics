import Gibbs.Recovery.Window
import Gibbs.Interfaces.Trace

/-!
# A marginal of a faithful state is faithful

A vanishing diagonal weight would force an entire system of matrix
units into the kernel of a unital representation.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery

variable {ρ : State μ} {σ : State κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {L : Energy κ}

lemma mean_square_zero (d : ρ.Faithful) {A : Op μ} (z : ρ.mean (Aᴴ*A) = 0) : A = 0 := by
  let R := ρ.spectrumLog.power (1/2)
  have u : R * R = ρ.mat := by unfold R;rw [State.log_half d, State.log_square d]
  have a : trace ((A*R)ᴴ * (A*R)) = 0 := by
    rw [conjTranspose_mul,show Rᴴ=R from Energy.power_star _ _,
      ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,u,Matrix.mul_assoc]
    exact z
  have b := trace_conjTranspose_mul_self_eq_zero_iff.mp a
  have k := congrArg (fun X => X * ρ.spectrumLog.power (-(1/2))) b
  simpa only [R,Matrix.mul_assoc,Energy.power_mul,add_neg_cancel,Energy.power_zero,
    mul_one,zero_mul] using k

lemma matrix_unit_acts (ρ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (i : κ) :
    f (Matrix.single i i 1) ≠ 0 := by
  intro h
  have a (j : κ) : f (Matrix.single j j 1) = 0 := by
    have t : (Matrix.single j i 1 : Op κ) * Matrix.single i i 1 * Matrix.single i j 1 =
        Matrix.single j j 1 := by simp only [Matrix.single_mul_single_same, one_mul]
    rw [← t,map_mul,map_mul,h,mul_zero,zero_mul]
  have q := congrArg f (Matrix.sum_single_one (m := κ) (α := ℂ))
  rw [map_sum,map_one] at q
  simpa [a] using congrArg ρ.mean q

lemma reduction_faithful (d : ρ.Faithful) (h : ∀ Y, ρ.mean (f Y) = σ.mean Y) :
    σ.Faithful := by
  intro i
  by_contra! u
  have e := le_antisymm u (σ.pos i)
  let A : Op κ := Matrix.single i i 1
  have p : Aᴴ*A = A := by
    simp [A, Matrix.conjTranspose_single, Matrix.single_mul_single_same]
  have z : ρ.mean ((f (A*σ.Uᴴ))ᴴ * f (A*σ.Uᴴ)) = 0 := by
    rw [← embed_star,← map_mul,h,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.mul_assoc σ.U _ A,p,State.mean_diag]
    simp only [← Matrix.mul_assoc, State.star_mul_U, one_mul]
    simp only [Matrix.mul_assoc,State.star_mul_U,mul_one]
    simp [A,Matrix.single_apply,e]
  have k := mean_square_zero d z
  have g := congrArg (fun W => W * f σ.U) k
  change f (A*σ.Uᴴ) * f σ.U = (0 : Op μ) * f σ.U at g
  rw [← map_mul,Matrix.mul_assoc,State.star_mul_U,mul_one,zero_mul] at g
  exact matrix_unit_acts ρ f i g

lemma reduction_log (d : ρ.Faithful) (h : ∀ Y, ρ.mean (f Y) = σ.mean Y) :
    Reduction ρ f σ σ.spectrumLog :=
  ⟨h,State.log_one (reduction_faithful d h)⟩

def startCol (i : ι) : Col ι ι := fun j => Matrix.single i j 1

lemma start_law (i : ι) : IsometryCol (startCol i) := by
  simp only [IsometryCol,startCol,conjTranspose_single, star_one, single_mul_single_same,
    one_mul, Matrix.sum_single_one]

end Recovery
end Gibbs
