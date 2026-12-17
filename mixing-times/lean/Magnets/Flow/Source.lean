import Magnets.Flow.Seed

/-! # Uniform factorization on separated sets of real fields -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {D : Energy (Bits Λ)} {α J β : ℝ} {R : ℕ} {E : Finset (Edge 2)}
  {f : Edge 2 → ℝ} {H₀ : Sample 2}

/-- The prefactor depends on the size of only the second patch. -/
structure Source (δ a : ℝ) (s : Site 2 → ℝ) (ρ : State (Bits Λ)) : Prop where
  signs : Signs s
  real : Plain ρ.mat
  positive : ∀ ⦃S G⦄, Word s δ S G → 0 < (ρ.mean G).re
  pair : ∀ ⦃S T G H n⦄, Word s δ S G → Word s δ T H → Apart n S T →
    (ρ.mean (G*H)).re ≤ (ρ.mean G).re * (ρ.mean H).re * exp (T.card*exp (-a*n))

lemma Guard.start (g : Guard s a C univ ρ.mat B) (h : Tiny δ C) : Source δ a s ρ := by
  have f (S : Region 2) : Free (univ : Finset Λ) S := fun _ _ => mem_univ _
  refine ⟨g.net.signs,g.net.real,?_,?_⟩
  · intro S G w
    obtain ⟨_,b⟩ := g.play h w (f S)
    exact b.mass
  intro S T G H n v w d
  have z := g.pair h v w (f S) (f T) d
  rw [normalized,mul_one,Matrix.mul_assoc] at z
  exact z

theorem source (R : ℕ) (p : 0 ≤ β) (k : 0 ≤ J) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧
      ∀ H ∈ unfrustrated 2 R β J, ∃ s, Source δ a s H.target := by
  obtain ⟨α,y,f⟩ := exponential R (show 0 ≤ β*J/4 by positivity)
  have e : 0 < α/16 := by positivity
  obtain ⟨C,l,v⟩ := seed_budget e
  have r : 0 < C := zero_lt_one.trans_le l
  have t : Tiny (1/4/C) C := ⟨by positivity,by rw [div_mul_cancel₀ _ r.ne'],l⟩
  refine ⟨_,_,t.pos,e,?_⟩
  intro H m
  obtain ⟨E,j,s,b⟩ := aligned p k m
  refine ⟨s,Guard.start (B:=seed (α/16)) ?_ t⟩
  exact ⟨thermal_net (Replica.root (b.thermal (by norm_num))),
    by rw [normalized];norm_num,e,v H.sites,fun _ _ _ _ _ _ u q z => seed_estimate b (f b _ _) u q z⟩

end Magnets.Lee.Flow
