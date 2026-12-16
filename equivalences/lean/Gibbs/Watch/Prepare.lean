import Gibbs.Watch.Field

/-! # Choose the gain before the reference error -/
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

lemma prepare (u : Regular F) (g : Gap F) (n : ℕ) (p : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ s : ℕ,
    ∀ H ∈ F, ∃ f : Site d → Op H.Space, Reads H n s δ C η f := by
  obtain ⟨C,j,o⟩ := Readout.available u g ((2*n+1)^d) p
  refine ⟨C,j,fun η b => ?_⟩
  obtain ⟨w,m⟩ := o η b
  refine ⟨n+w,?_⟩
  intro H l
  have h (x : Site d) : ∃ U : Op H.Space, U.PosSemidef ∧ ‖U‖ ≤ 1 ∧
      Supported (patch H.sites (n+w) x) U ∧ wt H.target U ≤ η ∧
      (x ∈ H.sites → ∀ T : Region d, patch H.sites (n+w) x ⊆ T → T ⊆ H.sites →
      ∀ E : Exterior H.sites T, discrepancy n (changed H E) H.target x ≤
        δ+C*wt (changed H E) U) := by
    by_cases e : x ∈ H.sites
    · obtain ⟨U,q⟩ := m H l _ hood_sub (nonempty_patch n e) (size_patch _ _ _)
      obtain ⟨t,r,y,z,k⟩ := single q
      exact ⟨U,t,r,y,z,fun _ => k⟩
    exact ⟨0,PosSemidef.zero,by simp,fun _ _ => ⟨Commute.zero_left _,Commute.zero_left _⟩,
      by simpa [wt] using b.le,fun t => (e t).elim⟩
  choose f v a r y z using h
  exact ⟨f,⟨⟨v,a,r,y⟩,z⟩⟩

lemma Reads.sum (u : Reads H n s δ C η f) (i : Q ⊆ H.sites) (j : S ⊆ H.sites)
    (o : hood H.sites Q s ⊆ S) (l : ℓ ≤ n) (E : Exterior H.sites S) :
    ∑ x ∈ Q, discrepancy ℓ (changed H E) H.target x ≤
      Q.card*δ+C*SpatialGradient.signal f Q (changed H E) := by
  rw [SpatialGradient.signal,←nsmul_eq_mul,←sum_const,Finset.mul_sum,←sum_add_distrib]
  refine sum_le_sum fun x k => (disc_mono _ _ _ l).trans (u.read x (i k) S ?_ j E)
  intro z t
  obtain ⟨a,r⟩ := near_patch.mp t
  exact o (mem_hood.mpr ⟨a,x,k,r⟩)

end Gibbs.Watch
