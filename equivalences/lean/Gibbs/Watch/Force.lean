import Gibbs.Watch.Squares

/-! # A small outer reading forces agreement on the inner square -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Watch
open CkgGap Double Rotation Threshold LocalAverage Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B Y Z P : Op μ} {ρ σ τ : State μ}
  {R r s n ℓ : ℕ} {H : Sample 2} {F : Family 2} {Λ I S Q T : Region 2}
  {J c C b θ ε δ γ v t u a M L η : ℝ} {x y z : Site 2} {U V : Op H.Space}
variable {f : Site 2 → Op H.Space} {w m K L' : ℕ}
open LevelExclusion

def Ready (F : Family 2) (R r ℓ : ℕ) (θ : ℝ) :=
  ∀ H ∈ F, ∀ (I : Region 2) (i : I ⊆ H.sites), I.Nonempty → Small I (4*r) →
    ∀ E : Exterior H.sites (hood H.sites I (Sweep.buffer R*r)),
    ∑ x ∈ Sweep.level H.sites I R r r, discrepancy ℓ (changed H E) H.target x ≤ θ*r^2 →
    Within (reduce i (changed H E)) (reduce i H.target) (1/64)

lemma empty {ρ σ : State (Bits Λ)} (i : I ⊆ Λ) (q : ¬I.Nonempty) :
    Within (reduce i ρ) (reduce i σ) (1/64) := by
  rw [Within,←State.tests_iff]
  intro A
  have s : Supported ∅ (localOp i A) :=
    (Supported.of_local i A).weaken (fun x h => (q ⟨x,h⟩).elim)
  obtain ⟨z,e⟩ := s.scalar
  simp only [reduce_mean,e,State.mean_smul,State.mean_one,sub_self,norm_zero]
  positivity

lemma force (g : Ready F R r ℓ θ) (j : H ∈ F) (p : 0 < δ) (q : 0 < C) (u : 0 < a)
    (l : (δ+C*(2*a))*vol 2 (ratio R) ≤ θ) (t : s ≤ r) (v : 0 < r) (k : ℓ ≤ n)
    (w : Reads H n s δ C η f) (x : Site 2)
    (E : Exterior H.sites (hood H.sites (patch H.sites (2*r) x) (Sweep.buffer R*r)))
    (e : wt (changed H E) (block (ratio R*r) f x) ≤ 2*a) :
    Within (reduce (hood_sub : patch H.sites (2*r) x ⊆ H.sites) (changed H E))
      (reduce hood_sub H.target) (1/64) := by
  let I := patch H.sites (2*r) x
  by_cases h : I.Nonempty
  · have b : Small I (4*r) := by
      rw [show 4*r = 2*(2*r) by omega]
      exact range_patch _ _ _
    apply g _ j _ _ h b
    have c := w.sum (Q:=Sweep.level H.sites I R r r) hood_sub hood_sub
      (Sweep.margin (Subset.refl _) t) k E
    apply (c.trans (captured q p (region _ _ _ _) w.toProbe e)).trans
    apply (mul_le_mul_of_nonneg_left (scale v (ratio R)) (show 0 ≤ δ+C*(2*a) by positivity)).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right l (sq_nonneg _)
  exact empty _ h

end Gibbs.Watch
