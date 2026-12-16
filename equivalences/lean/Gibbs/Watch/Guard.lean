import Gibbs.Watch.Force

/-! # Low energy excludes simultaneous transition values at two prescribed scales -/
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

structure Guard (F : Family 2) (n s K w r : ℕ) (δ C η a M : ℝ) : Prop where
  pos : 0 < M
  exclude : ∀ H ∈ F, ∀ f, Reads H n s δ C η f → ∀ x : Site 2,
    Excludes H (patch H.sites (w*r) x) (block r f x) (block (K*r) f x) a M

lemma shrink (E : Exterior H.sites T) (k : I ⊆ T) (l : T ⊆ H.sites) :
    changed H (E.shrink k l) = changed H E := rfl

lemma guard (b : Bounds F R J) (g : Ready F R r ℓ θ) (p : 0 < δ) (q : 0 < C)
    (u : 0 < a) (d : a ≤ 1/4) (o : η ≤ (a/8)^2)
    (l : (δ+C*(2*a))*vol 2 (ratio R) ≤ θ) (t : s ≤ r) (v : 0 < r) (k : ℓ ≤ n) :
    ∃ M, Guard F n s (ratio R) (pad R) r δ C η a M := by
  obtain ⟨M,z,h⟩ := unitBound b ((2*(pad R*r)+1)^2) u d
  refine ⟨M,z,?_⟩
  intro H j f a₁ x
  let I := patch H.sites (2*r) x
  have i : I ⊆ H.sites := hood_sub
  have y := a₁.toProbe
  refine (h H j (patch H.sites (pad R*r) x) hood_sub (size_patch _ _ _) I i
    (block r f x) (block (ratio R*r) f x) ?_).all z
  refine ⟨y.psd _ _,y.norm _ _,y.norm _ _,(y.rare _ _).trans o,
    y.locality (r:=r) (t:=2*r) x (by omega),?_⟩
  intro E e
  have j₁ := enclosure x H.sites r (Sweep.buffer R)
  have u₁ := force g j p q u l t v k a₁ x (E.shrink j₁ hood_sub)
  rw [shrink] at u₁
  exact u₁ e

end Gibbs.Watch
