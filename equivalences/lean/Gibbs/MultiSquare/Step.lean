import Gibbs.MultiSquare.Plan

/-! # The derivative cost becomes a telescoping difference -/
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

lemma step (t : 0 < θ)
    (b : Guard F B.n B.s B.K B.w r B.δ B.C B.η B.a M)
    (o : SpatialGradient.Profile F B.s κ C D) (c : 0 < C) (q : 0 < D)
    (e : Cut B.a ζ p) (v : Cost (Polynomial.derivative p) L) (m : Cost p N)
    (d : ∀ k ≥ l, Drop r k ε ∧ Drop (B.K*r) k ε ∧
      error B.s (B.w*r) k B.a C L M N D ε ζ ≤ θ) :
    Step B θ (price B.a C L) (fee B.a C L M (B.w*r)) r l := by
  intro H j f h G Q S W i g z
  have y := ratio_le B l
  have a₁ := SpatialGradient.read h.toProbe e B.pos B.small B.low (thin g y) z
  have a₂ := SpatialGradient.read h.toProbe e B.pos B.small B.low g z
  have p₁ : (0:ℝ) ≤ 1/2 := by norm_num
  have p₂ : (1:ℝ)/2+1/2 = 1 := by norm_num
  refine ⟨_,a₁.mix p₁ p₁ p₂ a₂,?_⟩
  intro σ
  obtain ⟨r₁,r₂,r₃⟩ := d l le_rfl
  obtain ⟨s₁,s₂,s₃⟩ := d _ y
  have b₁ := bill j h b o c q e v m B.pos B.small σ (thin i y) r₁ r₂ r₃
  have b₂ := bill j h b o c q e v m B.pos B.small σ i s₁ s₂ s₃
  exact (mix_cost p₁ p₁ p₂ b₁ b₂).mono (average_price z t _ _)

theorem progression (u : Bounds F R J) (B : Plan F) (t : 0 < θ) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ r : ℕ in atTop, ∃ A : ℝ, ∀ᶠ l : ℕ in atTop, Step B θ P A r l := by
  obtain ⟨κ,C,D,c,q,o⟩ := profile u B.s
  obtain ⟨ζ,h,y⟩ := tolerance B.pos c t
  obtain ⟨p,e⟩ := Threshold.choose B.pos B.small h
  obtain ⟨N,m⟩ := Threshold.cost p
  obtain ⟨L,v⟩ := Threshold.cost (Polynomial.derivative p)
  obtain ⟨ε,k,z⟩ := y L v.pos
  have pp : 0 < price B.a C L := mul_pos (rate_pos B.pos c)
    (mul_pos (by norm_num) (pow_pos v.pos 2))
  refine ⟨_,pp,?_⟩
  filter_upwards [B.guards] with r b
  obtain ⟨M,d⟩ := b
  have l := (LocalAverage.drop r k).and ((LocalAverage.drop (B.K*r) k).and
    (fine z B.s (B.w*r) M N D))
  obtain ⟨n,x⟩ := eventually_atTop.mp l
  refine ⟨fee B.a C L M (B.w*r),?_⟩
  filter_upwards [eventually_ge_atTop n] with l g
  exact step t d o c q e v m fun _ r => x _ (g.trans r)

end Gibbs.MultiSquare
