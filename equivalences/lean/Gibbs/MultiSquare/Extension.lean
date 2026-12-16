import Gibbs.MultiSquare.Width

/-! # Reproduce the exterior reading at surface entropy cost -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Polynomial
namespace Gibbs.MultiSquare
open CkgGap Rotation Deflection LocalAverage SpatialGradient Response
open Threshold Detector Watch LevelExclusion
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B Y Z P : Op μ} {ρ : State μ}
  {R r s n ℓ w m j k l K : ℕ} {H : Sample 2} {F : Family 2} {Λ I S Q T : Region 2}
  {J c C b θ ε δ γ v t u a M L η W D N ζ β : ℝ} {x y z : Site 2} {U V : Op H.Space}
  {f : Site 2 → Op H.Space} {σ : State H.Space} {p g : ℝ[X]}
variable {κ : Kernel 2}
variable {B : Plan F} {P₀ A₀ A₁ P₁ : ℝ} {G : Region 2}
variable {t₀ r₀ d₀ : ℕ}
open Separation
variable {α : ℕ}

lemma signal_copy (E : Exterior H.sites S) (i : T ⊆ H.sites) (t : Extends H E i σ)
    (g : Probe H s η f) (m : hood H.sites G s ⊆ T) :
    SpatialGradient.signal f G (changed H E) = SpatialGradient.signal f G σ := by
  refine sum_congr rfl fun x k => ?_
  have q := (g.support x).weaken ((Crossing.local_patch k le_rfl).trans m)
  obtain ⟨A,rfl'⟩ := Central.support q i
  rw [←rfl',wt,wt,t,changed_mean]

lemma copy (w : Bounds F R J) (j : H ∈ F) (g : Probe H s η f)
    (i : I ⊆ H.sites) (m : I.Nonempty) (h : Small I (α*r))
    (E : Exterior H.sites (hood H.sites I r)) (v : 0 < r) (l : 0 < n)
    (y : r/2+(s+n*R) ≤ r) (z : (r:ℝ) ≤ layers R*n) :
    ∃ σ : State H.Space, SpatialGradient.signal f (hood H.sites I (r/2)) (changed H E) =
      SpatialGradient.signal f (hood H.sites I (r/2)) σ ∧
      σ.entropy H.target ≤ (4*(J*(area α*layers R))+1)*r := by
  let G := hood H.sites I (r/2)
  have p : hood H.sites G (s+n*R) ⊆ hood H.sites I r := double_hood y
  obtain ⟨k,a,b,c⟩ := Crossing.select (w.range H j) (w.incident H j) w.nonneg l G s
  obtain ⟨σ,t,e⟩ := Crossing.extension H hood_sub ((hood_mono b).trans p) hood_sub E
  refine ⟨σ,signal_copy E _ t g (hood_mono a),?_⟩
  have d := (Nat.cast_le.mpr (card_le_card p)).trans (clipped h m i v)
  exact (e.trans (mul_le_mul_of_nonneg_left c (by norm_num))).trans (budget w.nonneg l z d)

lemma include_set (j : x ∈ I) (m : Small I (α*r)) :
    hood Λ I (r/2) ⊆ ball x ((α+1)*r) := by
  intro y t
  obtain ⟨_,z,k,d⟩ := mem_hood.mp t
  rw [add_mul,one_mul]
  exact mem_ball.mpr (((m x j z k).trans d).mono (by omega))

end Gibbs.MultiSquare
