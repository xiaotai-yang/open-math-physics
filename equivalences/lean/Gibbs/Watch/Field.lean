import Gibbs.LevelExclusion.Homogeneous

/-! # One positive field reads every smaller patch -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Watch
open CkgGap Double Rotation Threshold LocalAverage Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B Y Z P : Op μ} {ρ σ τ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L η : ℝ} {x y z : Site d} {U V : Op H.Space}
variable {f : Site d → Op H.Space} {w m K L' : ℕ}

lemma disc_mono (ρ σ : State (Bits Λ)) (x : Site d) (h : ℓ ≤ n) :
    discrepancy ℓ ρ σ x ≤ discrepancy n ρ σ x := by
  have j : patch Λ ℓ x ⊆ patch Λ n x := hood_mono h
  have i : patch Λ n x ⊆ Λ := hood_sub
  change Within (reduce _ _) (reduce _ _) _
  rw [Within,←State.tests_iff]
  intro A
  have k : Within (reduce i ρ) (reduce i σ) (discrepancy n ρ σ x) := le_rfl
  have t := (k.tests (localOp j A)).trans
    (mul_le_mul_of_nonneg_left (localOp_norm _ _) k.nonneg)
  rw [reduce_mean,reduce_mean,localOp_trans] at t
  rwa [reduce_mean,reduce_mean]

structure Reads (H : Sample d) (n s : ℕ) (δ C η : ℝ) (f : Site d → Op H.Space) : Prop
    extends Probe H s η f where
  read : ∀ y ∈ H.sites, ∀ T : Region d, patch H.sites s y ⊆ T → T ⊆ H.sites →
    ∀ E : Exterior H.sites T, discrepancy n (changed H E) H.target y ≤
      δ + C * wt (changed H E) (f y)

lemma single (q : Readout.Signal H
    (hood_sub : patch H.sites n x ⊆ H.sites)
    (hood H.sites (patch H.sites n x) w) δ C η U) :
    U.PosSemidef ∧ ‖U‖ ≤ 1 ∧ Supported (patch H.sites (n+w) x) U ∧ wt H.target U ≤ η ∧
    ∀ T : Region d, patch H.sites (n+w) x ⊆ T → T ⊆ H.sites →
    ∀ E : Exterior H.sites T, discrepancy n (changed H E) H.target x ≤
      δ+C*wt (changed H E) U := by
  have h : hood H.sites (patch H.sites n x) w ⊆ patch H.sites (n+w) x :=
    double_hood le_rfl
  obtain ⟨a,b,c,d,e⟩ := q
  exact ⟨a,b,c.weaken h,d,fun T l => e T (h.trans l)⟩

end Gibbs.Watch
