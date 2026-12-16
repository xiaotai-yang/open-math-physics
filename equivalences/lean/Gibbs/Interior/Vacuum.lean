import Gibbs.Interior.Windows

/-! # Local comparison with the product state from an expected number of failures -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interior
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ}
variable {d M m n r s k R : ℕ} {Λ I S T : Region d}
  {D : Layout d} {v : Vacuum D} {ω : State (D.V Λ)}
  {e : ℕ → ℝ} {Z : Site d → Op (D.V Λ)} {z : Site d}

lemma isometry [Nonempty μ] (f : Op ι →⋆ₐ[ℂ] Op μ) (X : Op ι) : ‖X‖ ≤ ‖f X‖ := by
  have a : (f (star X * X)).IsHermitian := by
    rw [map_mul,map_star,star_eq_conjTranspose]
    exact isHermitian_conjTranspose_mul_self _
  have h := norm_of f a
  rw [map_mul,map_star,CStarRing.norm_star_mul_self,CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg X,norm_nonneg (f X)]

lemma near_vacuum (v : Vacuum D) (ω : State (D.V Λ)) (i : I ⊆ Λ)
    (h : mass v ω I ≤ δ) {X : Op (D.V Λ)} (l : Local D i X) :
    ‖ω.mean X - (v.state Λ).mean X‖ ≤ 4*sqrt δ * ‖X‖ := by
  have k := (Direct.union v ω I).trans h
  rw [miss_at v i] at k
  have q : v.loss ω i ≤ δ := k
  have p := (Register.Vacuum.distance q).trans (v.read i).symm
  rw [add_zero] at p
  obtain ⟨Y,rfl⟩ := l
  have a := p.tests Y
  rw [State.onAlgebra_mean,State.onAlgebra_mean] at a
  exact a.trans (mul_le_mul_of_nonneg_left (isometry (D.incl i) Y) (by positivity))

end Gibbs.Interior
