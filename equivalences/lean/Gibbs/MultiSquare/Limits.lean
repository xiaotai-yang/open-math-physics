import Gibbs.MultiSquare.Layer

/-! # Select the cutoff precision before selecting the number of scales -/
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

open Topology

lemma volume_growth : Tendsto (vol 2) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun l : ℕ => (l:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro l
  rw [vol]
  nlinarith [Nat.cast_nonneg (α:=ℝ) l]

lemma vanishing (s w : ℕ) (M L C : ℝ) :
    Tendsto (fun l => tail s w l M L C) atTop (𝓝 0) := by
  have j := (volume_growth.const_div_atTop (2*vol 2 (s+s))).const_mul L
  have p := (volume_growth.const_div_atTop (L*C)).pow 2
  have t := ((p.const_mul factor).const_mul 2).const_mul (3*vol 2 w)
  simpa only [tail,edge,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    add_zero] using (((j.pow 2).const_mul 6).add (t.const_mul M))

lemma fine (z : rate a C * (6*L^2*ε+6*ζ^2) < θ) (s w : ℕ) (M N D : ℝ) :
    ∀ᶠ l : ℕ in atTop, error s w l a C L M N D ε ζ ≤ θ := by
  have p := (vanishing s w M L C).const_add (6*L^2*ε+6*ζ^2)
  have q := ((volume_growth.const_div_atTop (N*D)).pow 2).const_mul 2
  have h := (p.const_mul (rate a C)).add q
  simp only [add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero] at h
  exact (h.eventually_lt_const z).mono fun _ k => k.le

lemma tolerance (u : 0 < a) (c : 0 < C) (q : 0 < θ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ L : ℝ, 0 < L → ∃ ε : ℝ, 0 < ε ∧
      rate a C * (6*L^2*ε+6*ζ^2) < θ := by
  have r := rate_pos u c
  let z := θ/(rate a C*24)
  have z₁ : 0 < z := by unfold z;positivity
  refine ⟨√z,by positivity,fun L h => ⟨z/L^2,by positivity,?_⟩⟩
  rw [sq_sqrt z₁.le, mul_assoc 6 (L^2),mul_div_cancel₀ _ (by positivity)]
  have j : rate a C * 24 * z = θ := mul_div_cancel₀ _ (by positivity)
  linarith

end Gibbs.MultiSquare
